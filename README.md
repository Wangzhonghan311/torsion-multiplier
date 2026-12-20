# A counterexample to the torsion multiplier conjecture

**Zhonghan Wang** · 20 December 2026 · Preprint v1.0.1

The seven-page [paper](counterexample.pdf) proves that [Conjecture 7.1 in Feng, Kang, Kölsch, Schmidt and Xiang, v2](https://arxiv.org/abs/2612.09665v2) is false. Sections 1–4 give a proof independent of computation. Section 5 fixes a reproducible choice of the field generator. Section 6 describes the separate finite proof formalized in Lean.

The group is the direct product of four copies of the additive group of order 3 and a cyclic group of order 249680. Its order is 20224080. The binary difference set has 13312053 points, every nonzero difference has multiplicity 8762364, and its order is 4549689. The prime is 79. It divides 4549689 but not 20224080. The group order and difference-set order have gcd 81.

At the character of order 48 specified in Section 4 the quotient is (−7 + 4√−2)/9. Its quadratic trace is −14/9, which rules out every finite order. The unequal valuations above 3 are 4 and 2 when the valuation of 3 is normalized to 1. Nothing here resolves the coprime case of the classical multiplier problem.

## Run the checks

Run commands from the extracted directory. No code fetches research data or calls an online verification service.

**Standalone check.** Copy `verify.py` alone and use Python 3.10 or later. All Python files use the standard library.

```sh
python3 -I -S verify.py
```

It constructs the trace set in the quartic field, checks the generator, all relative differences, all base differences and the common-direction condition, and constructs every binary row. The lifted count follows from the checked factorization in Section 3. It evaluates the obstruction over the integers modulo the polynomial T^16 − T^8 + 1. The numerator of the quotient in the power basis is divided by the squared character norm. The optional flags `--rows NAME` and `--relative NAME` create new files.

**Both constructions and the controls.** A C++17 compiler is required. The following also runs a deliberate one-point corruption on a temporary copy.

```sh
python3 -I -S reproduce.py --faults
```

The independent program can also run by itself.

```sh
c++ -O3 -std=c++17 direct.cpp -o direct
./direct
```

It obtains the trace-one exponents by a quadratic recurrence over the field with 6241 elements. It implements the switch by exchanging pairs of positions. It computes all 20224080 difference multiplicities by a number-theoretic transform modulo 2013265921. The padded length 524288 separates positive and negative cyclic differences. The ternary coordinates are transformed separately. The program checks the prime, the transform orders, every output coefficient, and the total of 177210755074809 ordered pairs. Each count is at most 13312053, so no modular ambiguity remains. The second obstruction is the inequality 87 ≠ 98 for the 48th powers modulo 241 explained in Section 5.

The point rule follows from the four paired differences in Section 5. It agrees with the polynomial switch on all 648 bits. A one-point change in the test preserves cardinality and every character fiber in the certificate, but changes the difference count at (0,1) to 8762365. The full transform rejects it.

**Controls alone.**

```sh
python3 -I -S controls.py
```

The normalized order-765 set gives intersection numbers 32, 48, 64, 80 with frequencies 24, 720, 9, 12. The unit has order 5 and its coefficients multiplied by 9 are −1, 0, 1, 2. For the order-91 McFarland element the augmentation is 97 and the autocorrelation is 36[0] + 103G. At weights (13,7) of exact order 91, the constant power-basis coefficients of the two quotients are −28/36 for p = 2 and 18/36 for p = 3. There are 21 coefficients equal to 2. The program also exercises invalid inputs, the principal character and all character orders. The option `--data` regenerates `data/controls.json`.

## Formal proof

**Empty-kernel replay.** With Lean 4.37.0-rc2 installed, the following command checks a self-contained theorem export with the toolchain's `leanchecker --from-export`. It requires no installed Mathlib. It looks for the pinned toolchain in Elan's toolchains directory or on PATH.

```sh
python3 -I -S lean/replay.py
```

The export contains the proof terms for `TMC.counterexample` and `TMC.refutation` and their transitive dependencies. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. Large arithmetic identities use kernel reduction. The two targets have no compiler-backed decision axioms. The replay uses the default Lean kernel, so this check still relies on that implementation.

**Source rebuild.** The dependency versions are pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`. If the matching Mathlib and dependency builds already exist, use the following command with their packages directory.

```sh
python3 -I -S lean/replay.py --source --packages /path/to/.lake/packages
```

On a new installation one can prepare the pinned public dependencies with `lake exe cache get` from the `lean` directory, then run `python3 -I -S replay.py --source` there. Preparing dependencies needs network access. The proofs themselves build offline. The script rebuilds every project proof module in an empty directory, prints the definitions and axiom audit, compares the concrete points with the supplied data, exports both theorems and replays that fresh export. Compilation uses one thread. The original verification used Lean commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea` and Mathlib commit `4ff82958b7858075a295783dd7afde928a214438`.

| File under `lean/` | Mathematical role |
|---|---|
| `Counterexample.lean` | States the original claim for finite additive abelian groups, finite subsets, the integral difference equation and torsion units over the rationals. Proves its negation. |
| `ExampleData.lean`, `Input.lean` | Define the subset, including the triple of translated block lists and the complete relative exponent list encoded by gaps. |
| `Pack.lean`, `PackAgg.lean`, `Relative.lean` | Prove that the integer encoding uniquely determines the counts and certify the relative difference profile. |
| `LineTests.lean`, `Inversion.lean`, `Lift.lean` | Check all 40 directions, reconstruct the full base correlations, combine them, and deduce absence of repeated points from the diagonal. |
| `Phase.lean`, `Obstruction.lean`, `Recurrence.lean` | Recover the 48 counts and rule out an arbitrary positive period, with no cancellation by a group-ring element. |
| `Audit.lean`, `Emit.lean` | Print the actual statements and axiom dependencies and export the finite inputs for comparison. The emitter is separate from the proof. |

The Lean theorem uses the explicit relative data and verifies its needed properties. It does not assume a trace construction theorem. The two other programs regenerate the data from the field. The finite proof and the character proof can therefore be checked independently.

## Data and provenance

* `data/D.bin` is the complete set. Each cyclic coordinate c from 0 through 249679 occupies 11 bytes at offset 11c. Decode the little-endian unsigned integer. Bit 27x₀ + 9x₁ + 3x₂ + x₃ gives membership at (x₀,x₁,x₂,x₃,c). The seven unused high bits are zero. SHA-256 is `3eb30e1ef8c7a9241a7a343620d3bbeb340ea753e68a2e3b0590b18897f6cacd`.
* `lean/R.txt` contains the 6241 sorted exponents modulo 749040. Each i denotes (i mod 3, i mod 249680). The generator `lean/gaps.py` reconstructs `Input.lean`. The source rebuild checks the exact text and recovers the relative set and all 120 translated blocks from the Lean definitions.
* `data/theorems.jsonl.gz` is the compressed Lean export. The unpacked SHA-256 is `a3860129cef1efc8717109e5ddccb510909760a8ad6c41386886b7167db9f833`. The export contains the required parts of [Lean](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4).
* `SHA256SUMS` covers the supplied sources, paper, and certificate data. `counterexample.tex` is self-contained and was compiled with pdfLaTeX (three passes).

The construction uses the complemented Spence parameters and the relative difference set construction of Feng et al. The factor −1 + 2Z + 2Z³ on the component Z⁴ = −1 comes from [Gu, Lemma 2.2(ii)](https://doi.org/10.5281/zenodo.25184584). The eight-block switch and common translation direction let the binary lift preserve the unequal valuations. The paper states the precise scope of the result.

## Author contribution and use of AI

Zhonghan Wang led the research, set the research objectives and verification criteria, and checked the construction and all proofs. He takes responsibility for the manuscript. OpenAI Codex assisted with the construction and proofs, computational verification, Lean 4 formalization and drafting.

## License

The manuscript and original data are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original software and Lean sources use [Apache 2.0](LICENSE-APACHE). See [LICENSE](LICENSE) for third-party terms.
