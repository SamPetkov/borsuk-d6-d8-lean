# Errata and deviations

The reference is the accompanying manuscript of 14 December 2026 named in the [README](../README.md). The [statement checks](../lean/CheckStatements.lean) apply the two exported Lean bounds to the coordinate formulations in its introduction.

**0 source errata recorded · 2 documented differences.** This comparison concerns the statements above. We count a defect only when the text can be shown to assert a false statement.

1. **Form of the conclusion.** The introductory partition result uses finite covers in `borsuk_six` and `borsuk_eight`. The first-set assignment in the README proves the stated partition form.

2. **Scope.** The interval calculations in Section 7 have an exact arithmetic verifier separate from the Lean proof of the two uniform cover bounds.
