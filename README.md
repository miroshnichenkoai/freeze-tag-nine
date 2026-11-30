# Waking nine robots on the unit circle of a normed plane

In every normed plane, one awake robot at the centre of the unit disk can wake any set of at most nine
sleeping robots on the unit circle by time 1 + Λ, where Λ is half the perimeter of the largest
parallelogram inscribed in the disk. This is the boundary form of Conjecture 6 of Bonichon, Casteigts,
Gavoille and Hanusse for at most nine points. The conjecture itself, for any number of robots anywhere in
the disk, remains open.

The proof was found and formalized by Claude Opus 5.5 (Anthropic) under the direction of Artem
Miroshnichenko. It is checked by the Lean 4 kernel and by the independent kernel nanoda, and the Lean
statement was audited by a model of another family. No human referee has checked it yet.

<p align="center"><a href="paper/paper.pdf"><img src="assets/paper-card.png" alt="First page of the paper" width="70%"></a></p>

- Paper: [paper.pdf](paper/paper.pdf) (26 pages, [TeX source](paper/paper.tex))
- Lean statement: [lean/Challenge.lean](lean/Challenge.lean); proof: [lean/FreezeTag/MainFull.lean](lean/FreezeTag/MainFull.lean)
- Independent check: [verify.py](verify.py)
- Audit transcript: [verification.txt](verification.txt)
- Metadata: [formalization.yaml](formalization.yaml)

## The result

The problem comes from N. Bonichon, A. Casteigts, C. Gavoille and N. Hanusse,
[Freeze-Tag in L1 Has Wake-Up Time Five with Linear Complexity](https://arxiv.org/abs/2402.03258),
DISC 2024, LIPIcs 319, 9:1-9:16, [doi:10.4230/LIPIcs.DISC.2024.9](https://doi.org/10.4230/LIPIcs.DISC.2024.9),
Section 1:

> Conjecture 6. For any norm η, γ(η) = 1 + Λ(η).

Here γ(η) is the worst optimal makespan of a wake-up tree over all finite sets of sleeping robots in the
unit η-disk K, and Λ(η) = sup{η(u + v) + η(u − v) : u, v ∈ K}. BCGH prove γ(η) ≥ 1 + Λ(η) (their
Theorem 3) and the conjecture for ℓ1 and ℓ∞.

**Theorem 1.1.** Let η be a norm on ℝ². For every set P of at most nine points with η(p) = 1 there is a
wake-up tree rooted at the origin that visits every point of P exactly once and has makespan at most
1 + Λ(η). Hence OPT(P) ≤ 1 + Λ(η).

```lean
theorem FreezeTag.boundary_form_le_nine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) (P : Finset V) (hP : ∀ p ∈ P, ‖p‖ = 1)
    (hcard : P.card ≤ 9) :
    ∃ T : WTree V, (∀ p, p ∈ T.points ↔ p ∈ P) ∧ T.points.Nodup ∧ T.span 0 ≤ 1 + bigLambda V
```

| Paper | Lean declaration | File |
|---|---|---|
| Theorem 1.1 | `FreezeTag.boundary_form_le_nine` | `lean/FreezeTag/MainFull.lean` |
| Theorem 4.1 (Gao and Lau, planar case) | `FreezeTag.jamesConst_ge_sqrt_two` | `lean/FreezeTag/GaoLau.lean` |
| Theorems 4.2 and 4.9 (Gołąb) | `FreezeTag.perimeter_ge_six`, `FreezeTag.perimeter_le_eight` | `lean/FreezeTag/Golab.lean` |
| Theorem 4.3 (Fact 1 in polygon form) | `FreezeTag.fact1_of_finrank` | `lean/FreezeTag/Fact1Proof.lean` |
| Lemma 5.1 (served sides give a schedule) | `FreezeTag.exists_tree_of_served` | `lean/FreezeTag/Schedule.lean` |
| Proposition 6.1 and Lemma 6.2 | `FreezeTag.propG`, `FreezeTag.lemmaB` | `lean/FreezeTag/PropGGeom.lean` |
| Proposition 7.1 (three to eight points) | `FreezeTag.served_of_refute` | `lean/FreezeTag/ArcMain.lean` |
| Proposition 8.2 (nine points) | `FreezeTag.Chord.nine_of_plan` | `lean/FreezeTag/ChordMain.lean` |
| Lemma 9.1 (degenerate sets) | `FreezeTag.schedule_of_nondeg` | `lean/FreezeTag/ChordLimit.lean` |
| Corollary 1.2 (sets in weakly convex position) | not formalized (written argument) | `written/proofs/projection.md` |

**Fidelity.**
- Points of P are distinct positions (a `Finset`). Co-located robots lose nothing for this upper bound,
  because they can be attached by edges of length zero.
- A `WTree` is a binary wake-up tree whose root is the first point woken; the origin is the implicit
  parent of the root.
- Λ is the supremum formula of BCGH.
- The conclusion requires that the tree visits every point of P exactly once (membership and
  `List.Nodup`); without `Nodup` a repeated vertex would clone robots and the statement would be trivial.
- Only the upper bound, only points on the unit circle, only up to nine points.

## Verification

- **Versions.** Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1` at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
  (pinned in `lean/lake-manifest.json`).
- **Build.** `lake build` passes. There is no `sorry`, `admit`, own `axiom`, `native_decide`,
  `implemented_by`, `extern`, `opaque`, `unsafe`, `instance`, `notation` or `macro` in the 770 files of
  `lean/FreezeTag` (`evidence/forbidden_scan.txt`). The only `sorry` is the deliberate one in
  `Challenge.lean`.
- **Axioms.** `lake env lean Axioms.lean` prints
  `'FreezeTag.boundary_form_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- **Kernel replay.** `leanchecker` accepts every one of the 765 modules in the import closure of
  `FreezeTag.MainFull` (`evidence/`).
- **Comparator.** `lake comparator` with `lean/comparator.json` checks that `Solution.lean` proves exactly
  the statement of `Challenge.lean`, with no axioms beyond the three above, and that Lean's kernel and the
  independent kernel nanoda both accept the proof. Verdict: accepted, every stage passed, in the bubblewrap
  sandbox, 3 h 14 min on one machine (`evidence/comparator_report_2026-11-30.json`,
  `evidence/comparator_run_2026-11-30.txt`).
- **Statement audit.** GPT-6.2 Astra (OpenAI) translated the Lean statement back into mathematics blind,
  and a separate referee run compared it with the text of BCGH. Verdict: PASS (`verification.txt`).
  Claude Fable 5.2 reviewed the written arguments and the paper until a clean pass.
- **Independent computation.** `python3 -I verify.py 2026 20 300` computes exact optimal makespans, Λ and
  perimeters for polygonal norms in rational arithmetic. On 54 131 point sets over 180 random norms, it
  found no violation of OPT ≤ 1 + Λ and no perimeter outside [6, 8], and it recomputes two sets where
  equality holds. This is evidence, not part of the proof.
- **Not checked by any tool.** No tool checks that `Challenge.lean` says what the boundary form of
  Conjecture 6 means; that rests on reading the statement, on the audit above and on your own reading.
  Corollary 1.2 of the paper (sets in weakly convex position) is a written argument only
  (`written/proofs/projection.md`).

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean Axioms.lean
lake comparator --json        # needs bubblewrap; nanoda_bin ships with the Lean toolchain
cd .. && python3 -I verify.py 2026 20 300
```

The certificate modules are large (770 files, 33 MB of Lean). The build was run on a 30 GB machine, the
largest modules one at a time with a memory cap of 12 to 14 GB each; building several of them in parallel
can run out of memory. The `leanchecker` replay of the 759 older modules took 57 minutes with four
processes. `verify.py` takes about three minutes. The total build time was not recorded.

## How this was produced

Artem Miroshnichenko set the problem, the goals and the acceptance gates and took the decisions. Claude
Opus 5.5 (Anthropic) found the proof, wrote the search programs, the Lean development and the paper.
Claude Fable 5.2 reviewed the written arguments and the paper. GPT-6.2 Astra audited the Lean statement.
The paper was written with a pipeline adapted from Google's
[PaperOrchestra](https://github.com/google-research/paper-orchestra), and every reference was checked
against arXiv, Crossref, DataCite, zbMATH or HAL. Details are in `formalization.yaml`.

## Papers

The problem and the freeze-tag literature:
- N. Bonichon, A. Casteigts, C. Gavoille, N. Hanusse, *Freeze-Tag in L1 Has Wake-Up Time Five with Linear Complexity*, DISC 2024. [arXiv:2402.03258](https://arxiv.org/abs/2402.03258), [doi](https://doi.org/10.4230/LIPIcs.DISC.2024.9)
- N. Bonichon, C. Gavoille, N. Hanusse, S. Odak, *Euclidean freeze-tag problem on plane*, CCCG 2024. [HAL](https://hal.science/hal-04803161); full proofs in S. Odak, PhD thesis, University of Ottawa, 2025, Chapter 3. [uO Research](https://ruor.uottawa.ca/items/0cb74e09-dd3f-465e-909d-574b489c5e31)
- N. Bonichon, C. Gavoille, N. Hanusse, G. Le Bouder, T. Marcé, N. Morawietz, *Freeze-tag with return*, 2026. [arXiv:2606.21985](https://arxiv.org/abs/2606.21985)
- S. Alipour, A. Ahadi, K. Baghestani, S. Sahraei, M. Mirzaei, *Geometric freeze-tag problem*, Autonomous Agents and Multi-Agent Systems, 2026. [arXiv:2412.19706](https://arxiv.org/abs/2412.19706), [doi](https://doi.org/10.1007/s10458-026-09738-8)
- S. Alipour, A. Ahadi, K. Baghestani, *Improved wake-up time for Euclidean freeze-tag problem*, 2025. [arXiv:2507.16269](https://arxiv.org/abs/2507.16269)
- E. M. Arkin, M. A. Bender, S. P. Fekete, J. S. B. Mitchell, M. Skutella, *The freeze-tag problem: how to wake up a swarm of robots*, Algorithmica 2006. [doi](https://doi.org/10.1007/s00453-006-1206-1), [arXiv:cs/0402045](https://arxiv.org/abs/cs/0402045)

Minkowski geometry, the three facts proved again in Lean:
- S. Gołąb, *Quelques problèmes métriques de la géométrie de Minkowski*, 1932. [zbMATH](https://zbmath.org/3008747)
- J. Gao, K.-S. Lau, *On the geometry of spheres in normed linear spaces*, J. Austral. Math. Soc. A, 1990. [doi](https://doi.org/10.1017/S1446788700035230)
- J. J. Schäffer, *Geometry of Spheres in Normed Spaces*, 1976. [zbMATH](https://zbmath.org/3536669)
- A. C. Thompson, *Minkowski Geometry*, 1996. [doi](https://doi.org/10.1017/CBO9781107325845)
- H. Martini, K. J. Swanepoel, G. Weiß, *The geometry of Minkowski spaces, a survey. Part I*, 2001. [doi](https://doi.org/10.1016/S0723-0869(01)80025-6)

Lean:
- L. de Moura, S. Ullrich, *The Lean 4 theorem prover and programming language*, CADE 2021. [doi](https://doi.org/10.1007/978-3-030-79876-5_37)
- The mathlib Community, *The Lean mathematical library*, CPP 2020. [doi](https://doi.org/10.1145/3372885.3373824)

The paper cites 34 works; its bibliography has the full list.

## Repository layout

```
paper/paper.pdf, paper.tex   the paper
lean/                        Lake project: Challenge.lean, Solution.lean, comparator.json, Axioms.lean,
                             FreezeTag/ (770 files), tools/ (untrusted search and conversion scripts)
verify.py                    independent exact check
written/                     the written proof: notes, the search programs and their saved runs (see its README)
verification.txt             statement audit, gates and checksums
evidence/                    gate logs, keyword scan, verify.py output
formalization.yaml           metadata (mathlib-initiative schema v0.4)
```

## Citation

```bibtex
@misc{miroshnichenko2026freezetagnine,
  author       = {Artem Miroshnichenko and {Claude Opus 5.5}},
  title        = {Waking nine robots on the unit circle of a normed plane: the boundary form of the
                  freeze-tag conjecture for at most nine points, checked in {Lean}},
  year         = {2026},
  howpublished = {GitHub repository},
  url          = {https://github.com/miroshnichenkoai/freeze-tag-nine}
}
```

## License

MIT License, see [LICENSE](LICENSE).
