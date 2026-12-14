#!/usr/bin/env python3
"""
Self-contained, standard-library-only exact rational verifier for the finite
arithmetic certificates used in the proofs of:
  - Theorem 1 (b(8) <= 79, uniform diam(part)^2 <= (9999/10000) * D^2)
  - Theorem 2 (b(6) <= 27, uniform diam(part)^2 <= (9999/10000) * D^2)
  - Section 7 (42 exact rational multi-regime sufficient-tolerance certificates
    across dimensions d in {5, 6, 7, 8, 9} at uniform gap eta = eps = 10^-6)

Every proof-critical comparison is enforced in exact arbitrary-precision
rational or integer arithmetic (fractions.Fraction and int) via explicit
require() checks that raise ArithmeticError on failure, independent of Python's
-O optimization flag. Floating-point arithmetic (math.sqrt) is used strictly
for human-readable diagnostic display.
"""

from fractions import Fraction
import itertools
import math


def require(condition, message):
    """Unconditional runtime check (not disabled by python -O)."""
    if not condition:
        raise ArithmeticError(message)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def nullspace_1d_exact(mat):
    """Exact rational 1D nullspace via Gauss-Jordan elimination."""
    A = [[Fraction(x) for x in row] for row in mat]
    m, n = len(A), len(A[0])
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    if len(pivots) != n - 1:
        return None
    free_c = [c for c in range(n) if c not in pivots][0]
    v = [Fraction(0)] * n
    v[free_c] = Fraction(1)
    for idx, pc in enumerate(pivots):
        v[pc] = -A[idx][free_c]
    return v


def verify_attaining_vector_in_cross_cone(k, alpha, u, expected_norm_sq):
    """Verify u lies in K_{+alpha e_1} of W_k(alpha) and attains ||u||^2."""
    require(len(u) == k and u[0] == 1, "Attaining vector normalization mismatch")
    require(dot(u, u) == expected_norm_sq, f"Attaining ||u||^2 mismatch: {dot(u, u)} vs {expected_norm_sq}")
    target = alpha * u[0]
    # Check against all 2k cross generators
    for j in range(k):
        require(alpha * u[j] <= target and -alpha * u[j] <= target, f"Cross generator {j} defeated u")
    # Check against all 2^(k-1) even-parity halved-cube generators
    count_cube = 0
    for signs in itertools.product((1, -1), repeat=k):
        if sum(1 for s in signs if s == -1) % 2 == 0:
            count_cube += 1
            require(dot(signs, u) <= target, f"Cube generator {signs} defeated u")
    require(count_cube == (1 << (k - 1)), "Halved-cube generator count mismatch")


def verify_cross_cone_exhaustive(
    k,
    alpha,
    mu,
    expected_even_verts,
    expected_even_max,
    expected_odd_verts,
    expected_odd_max,
    attaining_vec,
):
    """
    Exhaustively enumerate ALL vertices of both the even-parity and odd-parity
    sorted cross-cone polytopes in R^k (normalized by a_0 = 1):
      1 = a_0 >= a_1 >= ... >= a_{k-1} >= 0
      Even parity: a_1 + ... + a_{k-1} <= alpha - 1
      Odd parity:  a_1 + ... + a_{k-2} - a_{k-1} <= alpha - 1
    Verify expected vertex counts, exact maxima, attaining vector membership,
    and 2/kappa - 1 >= -mu (equivalently kappa*(1 - mu) <= 2).
    """
    base_ineqs = []
    for i in range(k - 1):
        row = [Fraction(0)] * k
        row[i] = Fraction(1)
        row[i + 1] = Fraction(-1)
        base_ineqs.append(row)
    row_last = [Fraction(0)] * k
    row_last[k - 1] = Fraction(1)
    base_ineqs.append(row_last)

    even_row = [alpha - 1] + [Fraction(-1)] * (k - 1)
    odd_row = [alpha - 1] + [Fraction(-1)] * (k - 2) + [Fraction(1)]

    results = {}
    max_n2_all = Fraction(0)
    for label, extra, exp_v, exp_m in [
        ("EVEN", even_row, expected_even_verts, expected_even_max),
        ("ODD", odd_row, expected_odd_verts, expected_odd_max),
    ]:
        ineqs = base_ineqs + [extra]
        verts = set()
        for comb in itertools.combinations(range(len(ineqs)), k - 1):
            v = nullspace_1d_exact([ineqs[i] for i in comb])
            if v is None:
                continue
            for sgn in (1, -1):
                w = [sgn * x for x in v]
                if w[0] > 0 and all(dot(row, w) >= 0 for row in ineqs):
                    verts.add(tuple(x / w[0] for x in w))
        best_v = max(verts, key=lambda v: dot(v, v))
        best_n2 = dot(best_v, best_v)
        require(len(verts) == exp_v, f"Cross k={k} [{label}] vertex count {len(verts)} != {exp_v}")
        require(best_n2 == exp_m, f"Cross k={k} [{label}] max ||u||^2 {best_n2} != {exp_m}")
        results[label] = (len(verts), best_n2, best_v)
        if best_n2 > max_n2_all:
            max_n2_all = best_n2

    verify_attaining_vector_in_cross_cone(k, alpha, attaining_vec, max_n2_all)
    require(max_n2_all * (1 - mu) <= 2, f"Cross-cone bound failed: kappa={max_n2_all}, mu={mu}")
    bound_val = Fraction(2, 1) / max_n2_all - 1
    require(bound_val >= -mu, f"Cross-cone inner-product bound failed: {bound_val} < {-mu}")

    for label in ("EVEN", "ODD"):
        nv, n2, bv = results[label]
        print(
            f"  [PASS EXACT] Cross k={k} [{label:4s}] | verts={nv:2d} | "
            f"max ||u||^2 = {n2} ({float(n2):.7f}) at sorted |u|=({', '.join(str(x) for x in bv)})"
        )
    print(
        f"  [PASS EXACT] Cross k={k} total  | kappa = {max_n2_all} | "
        f"attained in K_{{alpha e_1}} at ({', '.join(str(x) for x in attaining_vec)}) | "
        f"2/kappa - 1 = {bound_val} ({float(bound_val):+.8f}) >= -{mu}"
    )
    return max_n2_all


def enumerate_chamber_rays_exact(k, alpha):
    """Enumerate all extreme rays of the sorted halved-cube chamber C_k(alpha)."""
    ineqs = []
    for i in range(k - 1):
        row = [Fraction(0)] * k
        row[i] = Fraction(1)
        row[i + 1] = Fraction(-1)
        ineqs.append(row)
    row_pair = [Fraction(0)] * k
    row_pair[k - 2] = Fraction(1)
    row_pair[k - 1] = Fraction(1)
    ineqs.append(row_pair)
    row_sum_hi = [Fraction(1)] * k
    row_sum_hi[0] -= alpha
    ineqs.append(row_sum_hi)

    rays = set()
    for comb in itertools.combinations(range(len(ineqs)), k - 1):
        v = nullspace_1d_exact([ineqs[i] for i in comb])
        if v is None:
            continue
        for sgn in (1, -1):
            w = [sgn * x for x in v]
            if all(dot(row, w) >= 0 for row in ineqs):
                s = sum(w)
                if s > 0:
                    rays.add(tuple(x / s for x in w))
    return sorted(rays)


def verify_cube_cone_exact(
    k,
    alpha,
    mu_num,
    mu_den,
    Lambda,
    rays_Z,
    c0_Z,
    expected_c0_norm_sq,
    expected_min_c0_dot,
    expected_min_int,
    expected_min_int_pair,
    expected_min_sum1,
    expected_min_sum1_pair,
):
    """
    Verify:
      1) Every ray in rays_Z has strictly positive coordinate sum.
      2) Exact chamber extreme-ray enumeration matches rays_Z up to positive
         scaling and permutation.
      3) ||c0_Z||^2 == expected_c0_norm_sq <= Lambda^2.
      4) c0_Z . r_a > 0 for every ray r_a in rays_Z, with exact expected minimum.
      5) All N^2 exact integer bilinear entries are strictly positive:
           (mu_den * Lambda^2) * (r_a . rev(r_b)) + mu_num * (c0_Z . r_a) * (c0_Z . r_b) > 0,
         matching expected integer minimum/pair and coordinate-sum-one minimum/pair.
    """
    require(all(sum(r) > 0 for r in rays_Z), f"Cube k={k}: non-positive ray coordinate sum")
    enum_rays = enumerate_chamber_rays_exact(k, alpha)
    scaled_Z = sorted(tuple(Fraction(x, sum(r)) for x in r) for r in rays_Z)
    require(len(enum_rays) == len(rays_Z), f"Ray count mismatch: {len(enum_rays)} vs {len(rays_Z)}")
    require(enum_rays == scaled_Z, "Enumerated extreme rays do not match integer ray table")

    c0_norm_sq = dot(c0_Z, c0_Z)
    require(c0_norm_sq == expected_c0_norm_sq, f"||c0_Z||^2 = {c0_norm_sq} != {expected_c0_norm_sq}")
    require(c0_norm_sq <= Lambda * Lambda, f"||c0_Z||^2 = {c0_norm_sq} > {Lambda * Lambda}")

    c0_dots = [dot(c0_Z, r) for r in rays_Z]
    require(min(c0_dots) == expected_min_c0_dot and min(c0_dots) > 0, "Unexpected min(c0 . r)")

    N = len(rays_Z)
    mu = Fraction(mu_num, mu_den)
    c0_scaled = tuple(Fraction(x, Lambda) for x in c0_Z)

    min_int_val = None
    min_int_pair = None
    min_sum1_val = None
    min_sum1_pair = None
    min_unit_val = None

    for a, ra in enumerate(rays_Z):
        sa = sum(ra)
        ra_sum1 = tuple(Fraction(x, sa) for x in ra)
        na2 = dot(ra, ra)
        for b, rb in enumerate(rays_Z):
            sb = sum(rb)
            rb_sum1 = tuple(Fraction(x, sb) for x in rb)
            nb2 = dot(rb, rb)
            int_val = (mu_den * Lambda * Lambda) * dot(ra, rb[::-1]) + mu_num * dot(c0_Z, ra) * dot(c0_Z, rb)
            require(int_val > 0, f"Integer bilinear entry not strictly positive at ({a}, {b}): {int_val}")
            if min_int_val is None or int_val < min_int_val:
                min_int_val = int_val
                min_int_pair = (a, b)

            frac_val = dot(ra_sum1, rb_sum1[::-1]) + mu * dot(c0_scaled, ra_sum1) * dot(c0_scaled, rb_sum1)
            require(frac_val > 0, f"Coordinate-sum-one bilinear entry <= 0 at ({a}, {b})")
            if min_sum1_val is None or frac_val < min_sum1_val:
                min_sum1_val = frac_val
                min_sum1_pair = (a, b)

            unit_val = float(int_val) / (mu_den * Lambda * Lambda * math.sqrt(na2 * nb2))
            if min_unit_val is None or unit_val < min_unit_val:
                min_unit_val = unit_val

    require(
        min_int_val == expected_min_int and min_int_pair == expected_min_int_pair,
        f"Integer min mismatch: got {min_int_val} at {min_int_pair}",
    )
    require(
        min_sum1_val == expected_min_sum1 and min_sum1_pair == expected_min_sum1_pair,
        f"Coordinate-sum-one min mismatch: got {min_sum1_val} at {min_sum1_pair}",
    )

    print(
        f"  [PASS EXACT] Cube  k={k} rays   | {N} rays matched up to positive scaling and permutation"
    )
    print(
        f"               ||c0||^2 = {c0_norm_sq} <= {Lambda * Lambda} = Lambda^2 "
        f"(||c0/Lambda||^2 = {Fraction(c0_norm_sq, Lambda * Lambda)} <= 1) | min(c0.r) = {min(c0_dots)}"
    )
    for a, (ra, dp) in enumerate(zip(rays_Z, c0_dots, strict=True)):
        print(f"               ray[{a:2d}] = {ra} | c0.r = {dp}")
    print(
        f"  [PASS EXACT] Cube  k={k} biln   | {N}x{N}={N*N} entries > 0 | "
        f"min_int = {min_int_val} at {min_int_pair}"
    )
    print(
        f"               min_sum1 = {min_sum1_val} ({float(min_sum1_val):.6e}) at {min_sum1_pair} | "
        f"min_unit_diag = {min_unit_val:.6e}"
    )


def verify_lower_layer_exact(R, t, mu, a0, b0, eta, label, verbose=True):
    """
    Verify all exact rational side-conditions of LowerLayer.lower_layer_diam_sq_le
    (including 1/2 < R and 2*R^2 < 1 so 0 < b < R) proving ||x - y||^2 <= 1 - eta
    throughout the lower layer. Returns the squared-corner slack s7.
    """
    require(R > Fraction(1, 2) and 2 * R * R < 1, f"{label}: need 1/2 < R < 1/sqrt(2)")
    b = (1 - 2 * R * R) / (2 * R)
    target = 1 - eta

    require(mu >= 0, f"{label}: mu < 0")
    require(0 < t < R, f"{label}: t out of (0, R)")
    require(0 < a0 <= t, f"{label}: a0 out of (0, t]")
    require(0 < b0 <= b < R, f"{label}: b0 or b out of range")

    ss = 2 * R * R * (1 + mu)
    crude_a = ss + 2 * a0 * b
    crude_b = ss + 2 * t * b0
    require(ss <= target, f"{label}: same-sign bound failed")
    require(crude_a <= target, f"{label}: crude_a bound failed")
    require(crude_b <= target, f"{label}: crude_b bound failed")

    da_lhs = b0 * b0 * (R * R - t * t)
    da_rhs = mu * mu * t * t * (R * R - b0 * b0)
    db_lhs = a0 * a0 * (R * R - b * b)
    db_rhs = mu * mu * b * b * (R * R - a0 * a0)
    require(da_lhs >= da_rhs, f"{label}: hderiv_a failed")
    require(db_lhs >= db_rhs, f"{label}: hderiv_b failed")

    corner_rhs = target - 2 * R * R - 2 * t * b
    corner_lhs_sq = 4 * mu * mu * (R * R - t * t) * (R * R - b * b)
    s7 = corner_rhs * corner_rhs - corner_lhs_sq
    require(corner_rhs >= 0, f"{label}: corner_rhs < 0")
    require(s7 >= 0, f"{label}: corner_sq failed")

    if verbose:
        f_corner = (
            2 * float(R) ** 2
            + 2 * float(t) * float(b)
            + 2 * float(mu) * math.sqrt((float(R) ** 2 - float(t) ** 2) * (float(R) ** 2 - float(b) ** 2))
        )
        print(
            f"  [PASS EXACT] {label:18s} | R={R} ({float(R):.6f}), t={t} ({float(t):.4f}), "
            f"b={float(b):.6f}"
        )
        print(
            f"               ss={float(ss):.6f}, crude_a={float(crude_a):.6f}, "
            f"crude_b={float(crude_b):.6f}, f(t,b)={f_corner:.8f} <= {float(target):.4f}"
        )
        print(
            f"               da: {float(da_lhs):.8e} >= {float(da_rhs):.8e} | "
            f"db: {float(db_lhs):.8e} >= {float(db_rhs):.8e}"
        )
    return s7


def verify_cov_cap_uniform_exact(d, r_lo, R_hi, t, xm, eps, label, expected_margin):
    """
    Verify the exact rational inequality of Theorem 3.5 / CovarianceLemma.covariance_cap_diam_sq_le
    using uniform Jung bounds c_lo = 1/(2(d+1)) and S_hi = d/(d+1) - (1-eps)/2 - 2*xm^2.
    """
    require(xm == t - (R_hi - r_lo), f"{label}: xm != t - (R_hi - r_lo)")
    require(d >= 1 and r_lo > 0 and xm >= 0 and eps >= 0, f"{label}: invalid parameters")

    c_lo = Fraction(1, 2 * (d + 1))
    trD_hi = Fraction(d, 2) - (d + 1) * r_lo * r_lo
    S_hi = Fraction(d, d + 1) - (1 - eps) / 2 - 2 * xm * xm
    S_pos = max(Fraction(0), S_hi)

    q_lo = (r_lo * xm + c_lo) ** 2 / (d + 1)
    q_hi = (Fraction(1, 2) - r_lo * r_lo) * eps / 2 + S_pos * S_pos / 16 + trD_hi / 4
    margin = q_lo - q_hi
    require(margin > 0, f"{label}: covariance cap failed: {float(q_lo)} <= {float(q_hi)}")
    require(margin == expected_margin, f"{label}: margin mismatch {margin} != {expected_margin}")

    print(
        f"  [PASS EXACT] {label:18s} | r_lo={r_lo}, R_hi={R_hi}, xm={xm} ({float(xm):.6f})"
    )
    print(
        f"               trD_hi={float(trD_hi):.7f}, S_hi={float(S_hi):.7f} | "
        f"Q_lo={float(q_lo):.7f} > Q_hi(eps)={float(q_hi):.7f}"
    )
    print(
        f"               exact margin Q_lo - Q_hi = {margin} ({float(margin):.9f})"
    )


def verify_cov_cap_regime_exact(d, r_lo, R_hi, t, xm, eps, label):
    """
    Verify the strengthened regime-dependent upper-cap inequality (Section 7):
    for r in (r_lo, R_hi], c >= c_lo = 1/2 - R_hi^2 and
    S_hi = 2*R_hi^2 - (1 - eps)/2 - 2*xm^2, while trD_hi = d/2 - (d+1)*r_lo^2
    and c <= 1/2 - r_lo^2. Returns exact margin Q_lo - Q_hi(eps).
    """
    require(xm == t - (R_hi - r_lo), f"{label}: xm != t - (R_hi - r_lo)")
    require(d >= 1 and 0 < r_lo < R_hi and xm >= 0 and eps >= 0, f"{label}: invalid parameters")

    c_lo = Fraction(1, 2) - R_hi * R_hi
    require(c_lo > 0, f"{label}: c_lo <= 0")
    trD_hi = Fraction(d, 2) - (d + 1) * r_lo * r_lo
    require(trD_hi >= 0, f"{label}: trD_hi < 0")
    S_hi = 2 * R_hi * R_hi - (1 - eps) / 2 - 2 * xm * xm
    S_pos = max(Fraction(0), S_hi)

    q_lo = (r_lo * xm + c_lo) ** 2 / (d + 1)
    q_hi = (Fraction(1, 2) - r_lo * r_lo) * eps / 2 + S_pos * S_pos / 16 + trD_hi / 4
    margin = q_lo - q_hi
    require(margin > 0, f"{label}: strengthened cov cap failed: {float(margin)}")
    return margin


def verify_section7_42_regimes():
    """
    Exact rational verification of all 42 multi-regime sufficient-tolerance
    certificates for Section 7 (d in {5, 6, 7, 8, 9}, eta = eps = 10^-6).
    """
    eta = Fraction(1, 10**6)
    eps = Fraction(1, 10**6)
    denom = 10**6

    specs = [
        (5, Fraction(12000, 100000), 635170, 645498, 9),
        (6, Fraction(9339, 100000), 647135, 654654, 9),
        (7, Fraction(7640, 100000), 655720, 661438, 8),
        (8, Fraction(6465, 100000), 662155, 666667, 8),
        (9, Fraction(5594, 100000), 667200, 670821, 8),
    ]

    total_regimes = 0
    global_min_s7 = None
    global_min_cap_margin = None

    for d, mu, first_num, final_num, exp_count in specs:
        # Build dyadic-increment endpoint list: first_num, +50, +100, +200, ..., truncated at final_num
        nums = [first_num]
        inc = 50
        while nums[-1] < final_num:
            nxt = min(final_num, nums[-1] + inc)
            nums.append(nxt)
            inc *= 2
        require(len(nums) == exp_count, f"d={d}: regime count {len(nums)} != {exp_count}")
        endpoints = [Fraction(x, denom) for x in nums]
        # Verify strict increase and coverage of Jung's radius R_d = sqrt(d/(2(d+1)))
        for i in range(len(endpoints) - 1):
            require(endpoints[i] < endpoints[i + 1], f"d={d}: endpoints not strictly increasing")
        jung_sq = Fraction(d, 2 * (d + 1))
        require(endpoints[-1] ** 2 >= jung_sq, f"d={d}: final endpoint does not cover Jung radius")
        require(endpoints[-2] ** 2 < jung_sq, f"d={d}: penultimate endpoint already exceeds Jung radius")

        min_s7_d = None
        min_cap_d = None
        for idx, R in enumerate(endpoints):
            b = (1 - 2 * R * R) / (2 * R)
            M = mu + Fraction(1, 10**5)
            t = R * (b * b - M * M * (R * R - b * b)) / (b * b + M * M * (R * R - b * b))
            a0 = t / 2
            b0 = b / 2
            s7 = verify_lower_layer_exact(R, t, mu, a0, b0, eta, f"S7 d={d} reg {idx+1}", verbose=False)
            if min_s7_d is None or s7 < min_s7_d:
                min_s7_d = s7
            if idx == 0:
                cap_margin = (1 - eta) - 4 * (R * R - t * t)
                require(cap_margin > 0, f"S7 d={d} reg 1 cap failed")
            else:
                r_lo = endpoints[idx - 1]
                xm = t - R + r_lo
                cap_margin = verify_cov_cap_regime_exact(d, r_lo, R, t, xm, eps, f"S7 d={d} reg {idx+1}")
            if min_cap_d is None or cap_margin < min_cap_d:
                min_cap_d = cap_margin

        total_regimes += len(endpoints)
        if global_min_s7 is None or min_s7_d < global_min_s7:
            global_min_s7 = min_s7_d
        if global_min_cap_margin is None or min_cap_d < global_min_cap_margin:
            global_min_cap_margin = min_cap_d

        # Bare-lens reference diagnostic at Jung radius R_d
        Rd = math.sqrt(d / (2.0 * (d + 1)))
        t_bare = math.sqrt(Rd * Rd - 0.25)
        b_bare = (1.0 - 2.0 * Rd * Rd) / (2.0 * Rd)
        mu_bare = (1.0 - 2.0 * Rd * Rd - 2.0 * t_bare * b_bare) / (
            2.0 * math.sqrt((Rd * Rd - t_bare * t_bare) * (Rd * Rd - b_bare * b_bare))
        )
        print(
            f"  [PASS EXACT] S7 d={d} | mu={float(mu):.5f} | regimes={len(endpoints)} "
            f"[{first_num}..{final_num}]/10^6 | min_s7={float(min_s7_d):.3e} | "
            f"min_cap_margin={float(min_cap_d):.3e} | bare_diag={mu_bare:.5f}"
        )

    require(total_regimes == 42, f"Expected 42 Section 7 regimes, got {total_regimes}")
    require(global_min_s7 > Fraction(4, 10**7), f"Unexpectedly small s7: {float(global_min_s7)}")
    require(global_min_cap_margin > Fraction(1, 10**5), f"Unexpectedly small cap margin: {float(global_min_cap_margin)}")
    print(
        f"  [PASS EXACT] Section 7 total: {total_regimes}/42 regimes certified in exact Fraction arithmetic "
        f"(min_s7={float(global_min_s7):.3e} > 4e-7, min_cap_margin={float(global_min_cap_margin):.3e} > 1e-5)"
    )


def main():
    eta = Fraction(1, 10000)
    eps = Fraction(1, 10000)
    require(eta == eps == Fraction(1, 10000), "Uniform gap mismatch")
    require(1 + 2 * 7 + (1 << 6) == 79, "d=8 piece count mismatch")
    require(1 + 2 * 5 + (1 << 4) == 27, "d=6 piece count mismatch")

    print("==============================================================================")
    print("THEOREM 1: EXACT RATIONAL CERTIFICATES FOR b(8) <= 79")
    print("           (uniform diam(part)^2 <= (9999/10000) * D^2)")
    print("==============================================================================")
    rays7Z = [
        (1, 1, 1, 0, 0, 0, 0),
        (25, 17, 17, 0, 0, 0, 0),
        (25, 25, 9, 0, 0, 0, 0),
        (1, 1, 1, 1, 0, 0, 0),
        (75, 34, 34, 34, 0, 0, 0),
        (50, 50, 9, 9, 0, 0, 0),
        (1, 1, 1, 1, 1, 0, 0),
        (50, 17, 17, 17, 17, 0, 0),
        (25, 25, 3, 3, 3, 0, 0),
        (1, 1, 1, 1, 1, 1, 1),
        (75, 17, 17, 17, 17, 17, 17),
        (125, 125, 9, 9, 9, 9, 9),
        (1, 1, 1, 1, 1, 1, -1),
        (50, 17, 17, 17, 17, 17, -17),
        (25, 25, 3, 3, 3, 3, -3),
    ]
    c0_7Z = (77, 26, 26, 26, 26, 26, -26)
    alpha7 = Fraction(59, 25)
    mu8 = Fraction(61, 1000)

    verify_cross_cone_exhaustive(
        7,
        alpha7,
        mu8,
        expected_even_verts=12,
        expected_even_max=Fraction(1331, 625),
        expected_odd_verts=12,
        expected_odd_max=Fraction(1331, 625),
        attaining_vec=(Fraction(1), Fraction(1), Fraction(9, 25), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
    )
    verify_cube_cone_exact(
        7,
        alpha7,
        61,
        1000,
        100,
        rays7Z,
        c0_7Z,
        expected_c0_norm_sq=9985,
        expected_min_c0_dot=129,
        expected_min_int=1015101,
        expected_min_int_pair=(0, 0),
        expected_min_sum1=Fraction(7209061, 34810000000),
        expected_min_sum1_pair=(13, 13),
    )

    R1_8 = Fraction(83, 125)
    t1_8 = Fraction(438, 1000)
    R2_8 = Fraction(2, 3)
    t2_8 = Fraction(405, 1000)
    require(0 < R1_8 < R2_8, "d=8 radius ordering failed")
    require(R2_8 * R2_8 == Fraction(4, 9), "d=8 Jung radius mismatch")

    cap1_8 = 4 * (R1_8 * R1_8 - t1_8 * t1_8)
    cap1_8_margin = (1 - eta) - cap1_8
    require(cap1_8_margin == Fraction(923, 250000) and cap1_8_margin > 0, "d=8 Case I cap failed")
    print(
        f"  [PASS EXACT] d=8 Case I cap     | 4(R^2 - t^2) = {cap1_8} ({float(cap1_8):.7f}) <= 9999/10000 "
        f"(margin={cap1_8_margin})"
    )
    s7_8I = verify_lower_layer_exact(R1_8, t1_8, mu8, Fraction(3, 10), Fraction(6, 100), eta, "d=8 Case I lower")
    require(s7_8I == Fraction(9835316431, 1722250000000000), "d=8 Case I s7 mismatch")
    verify_lower_layer_exact(R2_8, t2_8, mu8, Fraction(1, 4), Fraction(5, 100), eta, "d=8 Case II lower")
    verify_cov_cap_uniform_exact(
        8,
        R1_8,
        R2_8,
        t2_8,
        Fraction(1207, 3000),
        eps,
        "d=8 Case II cov",
        expected_margin=Fraction(3779792821, 1139062500000),
    )

    print("\n==============================================================================")
    print("THEOREM 2: EXACT RATIONAL CERTIFICATES FOR b(6) <= 27")
    print("           (uniform diam(part)^2 <= (9999/10000) * D^2)")
    print("==============================================================================")
    rays5Z = [
        (1, 1, 1, 0, 0),
        (64, 35, 35, 0, 0),
        (32, 32, 3, 0, 0),
        (1, 1, 1, 1, 1),
        (128, 35, 35, 35, 35),
        (32, 32, 1, 1, 1),
        (1, 1, 1, 1, -1),
        (64, 35, 35, 35, -35),
        (32, 32, 3, 3, -3),
    ]
    c0_5Z = (67, 37, 37, 37, -37)
    alpha5 = Fraction(67, 32)
    mu6 = Fraction(9, 100)

    verify_cross_cone_exhaustive(
        5,
        alpha5,
        mu6,
        expected_even_verts=8,
        expected_even_max=Fraction(2057, 1024),
        expected_odd_verts=8,
        expected_odd_max=Fraction(2249, 1024),
        attaining_vec=(Fraction(1), Fraction(35, 64), Fraction(35, 64), Fraction(35, 64), Fraction(-35, 64)),
    )
    verify_cube_cone_exact(
        5,
        alpha5,
        9,
        100,
        100,
        rays5Z,
        c0_5Z,
        expected_c0_norm_sq=9965,
        expected_min_c0_dot=141,
        expected_min_int=1178929,
        expected_min_int_pair=(0, 0),
        expected_min_sum1=Fraction(111701, 1122250000),
        expected_min_sum1_pair=(7, 7),
    )

    R1_6 = Fraction(6483, 10000)
    t1_6 = Fraction(4128, 10000)
    R2_6 = Fraction(6505, 10000)
    t2_6 = Fraction(398, 1000)
    R3_6 = Fraction(6547, 10000)
    t3_6 = Fraction(36, 100)
    require(0 < R1_6 < R2_6 < R3_6, "d=6 radius ordering failed")
    require(R2_6 * R2_6 < Fraction(3, 7) < R3_6 * R3_6, "d=6 Jung coverage failed")

    cap1_6 = 4 * (R1_6 * R1_6 - t1_6 * t1_6)
    cap1_6_margin = (1 - eta) - cap1_6
    require(cap1_6_margin == Fraction(1719, 5000000) and cap1_6_margin > 0, "d=6 Case I cap failed")
    print(
        f"  [PASS EXACT] d=6 Case I cap     | 4(R^2 - t^2) = {cap1_6} ({float(cap1_6):.7f}) <= 9999/10000 "
        f"(margin={cap1_6_margin})"
    )
    verify_lower_layer_exact(R1_6, t1_6, mu6, Fraction(25, 100), Fraction(8, 100), eta, "d=6 Case I lower")
    verify_lower_layer_exact(R2_6, t2_6, mu6, Fraction(25, 100), Fraction(7, 100), eta, "d=6 Case IIa lower")
    verify_cov_cap_uniform_exact(
        6,
        R1_6,
        R2_6,
        t2_6,
        Fraction(3958, 10000),
        eps,
        "d=6 Case IIa cov",
        expected_margin=Fraction(651525938862143, 857500000000000000),
    )
    verify_lower_layer_exact(R3_6, t3_6, mu6, Fraction(25, 100), Fraction(6, 100), eta, "d=6 Case IIb lower")
    verify_cov_cap_uniform_exact(
        6,
        R2_6,
        R3_6,
        t3_6,
        Fraction(3558, 10000),
        eps,
        "d=6 Case IIb cov",
        expected_margin=Fraction(2519251026116967, 857500000000000000),
    )

    print("\n==============================================================================")
    print("SECTION 7: EXACT RATIONAL 42-REGIME SUFFICIENT-TOLERANCE CERTIFICATES")
    print("           (d in {5, 6, 7, 8, 9}, strengthened regime cap, eta = eps = 10^-6)")
    print("==============================================================================")
    verify_section7_42_regimes()

    print("\nALL EXACT RATIONAL AND INTEGER CERTIFICATES PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
