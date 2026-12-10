# KQK on generalized chessboards: the Kb2 upper bound

A partial result for [OEIS A225551](https://oeis.org/A225551) and the [Left to Solve problem](https://lefttosolve.com/p/oeis-a225551). This repository does **not** claim to solve the full conjecture.

## Result and scope

Use zero-based coordinates, White to move, with white king `(0,0)`, white queen `(1,0)`, and black king `(t,t)` on an odd `n = 2t - 1` board. For every `t ≥ 38` (`n ≥ 75`), White can force mate in at most `3t - 4` White moves, starting with Kb2 and covering all six legal Black replies. This equals `2n - 3 - floor(n/2)`. It is an **upper bound on one starting family**, not a lower bound or a result about every start or even boards.

The final Lean theorem is [`kb2_all_six_orig_unconditional_2t1`](Proof/Round11FullOrigClock.lean), which proves start legality and the `Win` predicate. The [axiom audit](evidence/lean-root-audit.txt) reports no `sorryAx` and no extra theorem hypotheses beyond the size bound. There are 44 Lean compiler-generated axioms from upstream `native_decide` certificate checks, plus the three standard axioms. This is **not** a kernel-only, compiler-axiom-free certificate.

The [finite results](evidence/odd-9-to-73.txt) separately report exact distances on all 33 odd boards from 9 to 73. The first 32 were computed with CPU retrograde search; 73 was computed with compressed CUDA and has an independent initial placement count, not an independent full CPU table. The finite runs are computational evidence, not Lean lemmas in this release. The stand-alone CUDA code and its recorded result are under [`finite/cuda`](finite/cuda).

## Contribution credit

- **5/6** of the original-clock Black replies: GPT-6.2 Astra, GPT-6.2 Sol, Dots (零), and Dexiu Zhang.
- **1/6**, the remaining original-clock reply: Neon.

This split refers to six branches after Kb2, not to fractions of the general conjecture. The [original Lean problem statement](https://github.com/lefttosolve2/open-math-agents/blob/7ce5ed01e7b1981f335f00b3f960deda6ea85c23/statements/oeis-a225551.lean) credits Sudharsan Rajendiran. `SolRules.lean` contains the local rule definitions used by this proof.

## Rebuild

Requires [Elan](https://github.com/leanprover/elan), Python 3.10+, Lean 4.33.1 (pinned in `lean-toolchain`), and the exact Mathlib revision in `lake-manifest.json`. From the repository root:

    lake exe cache get
    lake env python build-proof.py --jobs 5
    python audit-root.py .proof-build/logs/Round11FullOrigClock.log

For a clean check, use a fresh checkout or a new output directory. The build starts from the checked-in Lean sources and certificate data and uses the pinned external package cache. The archive modules needed by `L39Archive` and `L39Value` are built from source in the same dependency graph, rather than read from legacy local paths. No precompiled project artifacts are required or committed.

The [Windows standalone build record](evidence/standalone-build.txt) reports an empty-output rebuild of all 1,461 project modules, with a checkpoint to change the worker count. The final audit matched both released theorem statements and their axiom sets.

### CUDA reproduction

On a Windows CUDA host with Python 3.10+ and the matching CUDA 13 NVRTC runtime DLLs, set the KQK_NVRTC_DIR environment variable to their directory. From finite/cuda, run python run-cuda.py 73, then python check-census.py 73. The current CUDA compilation target is sm_120. The sample ran on a GeForce RTX 5090 D v2 with 16.269 GiB of state tables.

## Upstream attribution

The local Lean rule definitions adapt the pinned Left to Solve statement, replacing its broad imports and omitting the open-problem placeholder. See the upstream Apache-2.0 [license](third_party/open-math-agents/LICENSE) and [notice](third_party/open-math-agents/NOTICE). Mathlib is a separately fetched dependency. The third-party notice is not a blanket license for newly contributed material.
