# Reproducing the Borsuk covers in dimensions six and eight

The Lean library proves that every set of real coordinate vectors whose pairwise squared Euclidean distances are at most `D²`, with `D > 0`, admits a cover by 27 sets in dimension six and 79 in dimension eight. Within each set of the cover, squared distances are at most `(9999/10000) D²`. Assigning each point to the first set containing it and discarding empty parts gives the partitions in the paper.

The formalized results are the two covering theorems. The arithmetic checks of the additional 42 radius intervals in Section 7 use the Python verifier in the preprint archive.

## Reproduce the patched replay

Use Python 3.10 or later, Git, and Lean's [elan](https://github.com/leanprover/elan) toolchain manager. The extraction step is offline. The Lake commands need the required dependencies or network access to obtain them. Run the following in this directory, substituting the name of your Python executable for `python` if necessary.

~~~sh
python -B extract.py --version 4.33.1 replay433
cd replay433
lake env lean --version
lake exe cache get
lake build BorsukCov
~~~

The Mathlib commit is `0df444a360eaa60ab8c11dca51a86af692955474`. The library uses the Lean 4.33.1 toolchain, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The extractor uses the dependency pins in [lake-manifest-v433.json](lake-manifest-v433.json) and changes only lines 150 and 235 of `BorsukCov/Cones.lean` among the six Lean files. [The diff](lean_borsuk_v433.patch) shows the two tactic edits. The extractor already applies them.

## Reproduce the original build

Start again from the companion directory in a separate terminal. This version reproduces the original sources listed in the paper.

~~~sh
python -B extract.py --version 4.32.0 original432
cd original432
lake env lean --version
lake exe cache get
lake build BorsukCov
~~~

The original lockfile pins Mathlib to `81a5d257c8e410db227a6665ed08f64fea08e997`. The paper uses the 4.33.1 replay as a check following kernel fixes.

## What to check

In a fresh build, the two statements of interest are `BorsukCov.borsuk_six` and `BorsukCov.borsuk_eight` in `BorsukCov/JungContact.lean`. Their only geometric assumption is the pairwise distance bound. The earlier lemmas in `BorsukCov/MainTheorems.lean` assume an aligned contact system, which `JungContact.lean` constructs. The two modules print six axiom reports in total. Each should list only `propext`, `Classical.choice`, and `Quot.sound`.

[extract.py](extract.py) verifies the archive SHA-256, all nine file hashes, the file names, and the bytes written. It requires a new output directory. In replay mode it also verifies the replacement dependency manifest and the resulting `Cones.lean`. Both versions have been extracted with Python optimization enabled and checked against the expected bytes. This packaging check does not run the Lean kernel.

The original [source archive](lean_borsuk_sources.txt) is preserved byte for byte. Use the extractor above in place of its embedded command, which contains indentation and character-encoding errors in the instructions. The nine source blocks themselves match their checksums. If a text editor has converted the archive's line endings, restore the original from the repository before extracting.
