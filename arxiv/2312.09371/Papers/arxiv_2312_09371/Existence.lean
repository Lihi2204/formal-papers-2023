module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v-I$ into $5$-stars", arXiv:2312.09371,
   https://arxiv.org/abs/2312.09371v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09371.NecessaryConditions
public import Papers.arxiv_2312_09371.BalancedStarArrays
public import Papers.arxiv_2312_09371.SmallCases

/-!
# Section 6: Small Cases ($v = 42, 102$) and the Main Existence Theorem

This module completes the formalization of Section 6 of Jehyun Lee and Melissa Keranen,
*Uniformly resolvable decompositions of $K_v - I$ into $5$-stars* (`arXiv:2312.09371v1`), under
standard Lean axioms:

1. **Lemma 6.1 (`decomp_v42`)** and **Lemma 6.2 (`decomp_v102`)**: resolvable decompositions of
   `K₄₂ - I` and `K₁₀₂ - I` into `5`-star factors via Lemma 5.1
   (`partII_decomp_of_balancedStarArrays`) applied to the base factors and Figure 1 / Figure 2
   balanced star arrays from `SmallCases.lean`.
2. **Sufficiency (`hasKvMinusIDecomp_of_mod_thirty`)**: for every `v ≡ 12 [MOD 30]`, splitting
   `v = 180 * m + r` across the six residue classes `r ∈ {12, 42, 72, 102, 132, 162}` yields a
   resolvable decomposition of `K_v - I` into `5`-star factors.
3. **Main Theorem / Theorem 6.4 (`exists_kvMinusI_fiveStarDecomp_iff_mod_thirty`)**: for every
   `v > 2`, `K_v - I` admits a resolvable decomposition into `5`-star factors if and only if
   `v ≡ 12 [MOD 30]` — together with universal `1`-factor (`IsPerfectMatching` /
   `SimpleGraph.IsOneFactor`), `(K₂, K_{1,5})-URD(v; 1, s)`, and unconditional `v : ℕ`
   classifications, plus concrete non-vacuity instantiations across all six residue classes modulo
   `180`.

## Main declarations

- `Papers.arxiv_2312_09371.decomp_v42`: Lemma 6.1 (`v = 42`).
- `Papers.arxiv_2312_09371.decomp_v102`: Lemma 6.2 (`v = 102`).
- `Papers.arxiv_2312_09371.hasKvMinusIDecomp_of_mod_thirty`: sufficiency for all
  `v ≡ 12 [MOD 30]`.
- `Papers.arxiv_2312_09371.exists_kvMinusI_fiveStarDecomp_iff_mod_thirty`: Main Theorem /
  Theorem 6.4 for `2 < v`.
- `Papers.arxiv_2312_09371.isStarFactorDecomposition_kvMinusI_iff_mod_thirty`: Main Theorem for
  an arbitrary perfect matching `I` of `K_v` (`2 < v`).
- `Papers.arxiv_2312_09371.isStarFactorDecomposition_kvMinusOneFactor_iff_mod_thirty`: Main
  Theorem for an arbitrary `SimpleGraph.IsOneFactor` of `K_v` (`2 < v`).
- `Papers.arxiv_2312_09371.exists_urd_pos_iff_mod_thirty`: `(K₂, K_{1,5})-URD(v; 1, s)` (`s ≥ 1`)
  classification for `0 < v`.
- `Papers.arxiv_2312_09371.isK2StarURD_iff_mod_thirty`: exact factor-count
  `(K₂, K_{1,5})-URD(v; 1, 3 * (v - 2) / 5)` classification for `2 < v`.
- `Papers.arxiv_2312_09371.hasKvMinusIDecomp_iff_all`: complete unconditional classification over
  all `v : ℕ` (`v = 0 ∨ v = 2 ∨ v ≡ 12 [MOD 30]`).

## Source correspondence

- `main.tex` (`arXiv:2312.09371v1`), Section 1 (Main Theorem,
  line 132) and Section 6 (Lemmas 6.1–6.2 and Theorem 6.4, lines 1063–1446).

## Formalization Notes

At the degenerate boundary `v = 2` (`s = 0` `5`-star factors), `K₂ - I = ⊥` admits a vacuous
`0`-factor decomposition (`kvMinusIDecomp_counterexample_v2`), so the sharp equivalence
`HasKvMinusIDecomp 5 v ↔ v ≡ 12 [MOD 30]` requires `2 < v` (equivalently `1 ≤ s` in the URD
formulation); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_09371

open SimpleGraph

/-! ### Lemmas 6.1 and 6.2: Small cases `v = 42` and `v = 102` -/

/-- Lemma 6.1: when `v = 42`, `K₄₂ - I` admits a resolvable decomposition into
`5`-star factors. -/
theorem decomp_v42 : HasKvMinusIDecomp 5 42 :=
  partII_decomp_of_balancedStarArrays baseFactor_v42 balancedStarArrays_v42

/-- Lemma 6.2: when `v = 102`, `K₁₀₂ - I` admits a resolvable decomposition
into `5`-star factors. -/
theorem decomp_v102 : HasKvMinusIDecomp 5 102 :=
  partII_decomp_of_balancedStarArrays baseFactor_v102 balancedStarArrays_v102

/-! ### Sufficiency across all six residue classes modulo `180` -/

/-- Sufficiency half of Theorem 6.4: for every `v ≡ 12 [MOD 30]`, there exists a `1`-factor `I`
of `K_v` and a resolvable decomposition of `K_v - I` into `5`-star factors. -/
theorem hasKvMinusIDecomp_of_mod_thirty {v : ℕ} (hmod : v ≡ 12 [MOD 30]) :
    HasKvMinusIDecomp 5 v := by
  rw [Nat.ModEq] at hmod
  let m := v / 180
  have hv_split :
      v = 180 * m + 12 ∨ v = 180 * m + 42 ∨ v = 180 * m + 72 ∨
        v = 180 * m + 102 ∨ v = 180 * m + 132 ∨ v = 180 * m + 162 := by
    omega
  rcases hv_split with hv | hv | hv | hv | hv | hv
  · by_cases hm0 : m = 0
    · have hv12 : v = 12 := by omega
      exact hv12 ▸ decomp_v12
    · have hm1 : 1 ≤ m := by omega
      have hv_eq : v = 6 * (30 * m + 2) := by omega
      exact hv_eq ▸ (blueprint_t2 m hm1).hasKvMinusIDecomp (by omega)
  · by_cases hm0 : m = 0
    · have hv42 : v = 42 := by omega
      exact hv42 ▸ decomp_v42
    · have hm1 : 1 ≤ m := by omega
      have hv_eq : v = 6 * (30 * m + 7) := by omega
      exact hv_eq ▸ (blueprint_t1 m hm1).hasKvMinusIDecomp (by omega)
  · have hv_eq : v = 6 * (30 * m + 12) := by omega
    exact hv_eq ▸ (blueprint_t0 m).hasKvMinusIDecomp (by omega)
  · by_cases hm0 : m = 0
    · have hv102 : v = 102 := by omega
      exact hv102 ▸ decomp_v102
    · have hm1 : 1 ≤ m := by omega
      have hv_eq : v = 6 * (30 * m + 17) := by omega
      exact hv_eq ▸ (blueprint_t5 m hm1).hasKvMinusIDecomp (by omega)
  · have hv_eq : v = 6 * (30 * m + 22) := by omega
    exact hv_eq ▸ (blueprint_t4 m).hasKvMinusIDecomp (by omega)
  · have hv_eq : v = 6 * (30 * m + 27) := by omega
    exact hv_eq ▸ (blueprint_t3 m).hasKvMinusIDecomp (by omega)

/-! ### Main Theorem / Theorem 6.4 and equivalent `1`-factor / URD classifications -/

/-- Main Theorem / Theorem 6.4 (sharp `v > 2` repair): for every `v > 2`, there exists a
resolvable decomposition of `K_v - I` into `5`-star factors if and only if `v ≡ 12 [MOD 30]`. -/
theorem exists_kvMinusI_fiveStarDecomp_iff_mod_thirty {v : ℕ} (hv : 2 < v) :
    HasKvMinusIDecomp 5 v ↔ v ≡ 12 [MOD 30] :=
  ⟨ness_kvMinusIDecomp_mod_thirty hv, hasKvMinusIDecomp_of_mod_thirty⟩

/-- Universal `1`-factor (`Subgraph.IsPerfectMatching`) form of the Main Theorem: for `v > 2` and
any perfect matching `I` of `K_v`, `K_v - I` decomposes into `5`-star factors if and only if
`v ≡ 12 [MOD 30]`. -/
theorem isStarFactorDecomposition_kvMinusI_iff_mod_thirty {v : ℕ} (hv : 2 < v)
    (I : (completeGraph (Fin v)).Subgraph) (hI : I.IsPerfectMatching) :
    IsStarFactorDecomposition 5 (completeGraph (Fin v) \ I.spanningCoe) ↔ v ≡ 12 [MOD 30] := by
  have hEven : Even v := by simpa using hI.even_card
  constructor
  · intro hDecomp
    exact ness_kvMinusIDecomp_mod_thirty hv (hasKvMinusIDecomp_iff.mpr ⟨I, hI, hDecomp⟩)
  · intro hmod
    exact (hasKvMinusIDecomp_iff_forall_perfectMatching 5 v hEven).mp
      (hasKvMinusIDecomp_of_mod_thirty hmod) I hI

/-- Universal `SimpleGraph.IsOneFactor` form of the Main Theorem: for `v > 2` and any `1`-factor
`hμ : (completeGraph (Fin v)).IsOneFactor μ`, `K_v \ hμ.toSimpleGraph` decomposes into `5`-star
factors if and only if `v ≡ 12 [MOD 30]`. -/
theorem isStarFactorDecomposition_kvMinusOneFactor_iff_mod_thirty {v : ℕ} (hv : 2 < v)
    {μ : Fin v → Fin v} (hμ : (completeGraph (Fin v)).IsOneFactor μ) :
    IsStarFactorDecomposition 5 (completeGraph (Fin v) \ hμ.toSimpleGraph) ↔
      v ≡ 12 [MOD 30] := by
  have hSpan : hμ.toSubgraph.spanningCoe = hμ.toSimpleGraph := by
    ext x y
    simp [Subgraph.spanningCoe_adj, IsOneFactor.toSubgraph_adj, IsOneFactor.toSimpleGraph_adj]
  rw [← hSpan]
  exact isStarFactorDecomposition_kvMinusI_iff_mod_thirty hv hμ.toSubgraph
    hμ.isPerfectMatching_toSubgraph

/-- `(K₂, K_{1,5})-URD` form of the Main Theorem: for `0 < v`, a `(K₂, K_{1,5})-URD(v; 1, s)` with
`1 ≤ s` exists if and only if `v ≡ 12 [MOD 30]`. -/
theorem exists_urd_pos_iff_mod_thirty {v : ℕ} (hv : 0 < v) :
    (∃ s ≥ 1, IsK2StarURD v 5 1 s) ↔ v ≡ 12 [MOD 30] := by
  constructor
  · rintro ⟨s, hs, hURD⟩
    exact ness_urd_mod_thirty hv hs hURD
  · intro hmod
    obtain ⟨s, hURD⟩ :=
      (hasKvMinusIDecomp_iff_exists_isK2StarURD 5 v).mp (hasKvMinusIDecomp_of_mod_thirty hmod)
    have hv_gt2 : 2 < v := by
      rw [Nat.ModEq] at hmod
      omega
    have hfc := (ness_urd_factor_count hv hURD).2
    exact ⟨s, by omega, hURD⟩

/-- Exact factor-count `(K₂, K_{1,5})-URD` classification: for `2 < v`, a
`(K₂, K_{1,5})-URD(v; 1, 3 * (v - 2) / 5)` exists if and only if `v ≡ 12 [MOD 30]`. -/
theorem isK2StarURD_iff_mod_thirty {v : ℕ} (hv : 2 < v) :
    IsK2StarURD v 5 1 (3 * (v - 2) / 5) ↔ v ≡ 12 [MOD 30] := by
  have hv0 : 0 < v := by omega
  constructor
  · intro hURD
    have hfc := (ness_urd_factor_count hv0 hURD).2
    exact ness_urd_mod_thirty hv0 (by omega) hURD
  · intro hmod
    obtain ⟨s, _, hURD⟩ := (exists_urd_pos_iff_mod_thirty hv0).mpr hmod
    have hfc := (ness_urd_factor_count hv0 hURD).2
    have hs_eq : s = 3 * (v - 2) / 5 := by omega
    exact hs_eq ▸ hURD

/-- Complete unconditional classification over all `v : ℕ`: `K_v - I` admits a resolvable
decomposition into `5`-star factors if and only if `v = 0`, `v = 2`, or `v ≡ 12 [MOD 30]`. -/
theorem hasKvMinusIDecomp_iff_all (v : ℕ) :
    HasKvMinusIDecomp 5 v ↔ v = 0 ∨ v = 2 ∨ v ≡ 12 [MOD 30] := by
  rcases v with _ | _ | _ | n
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hasKvMinusIDecomp_zero 5⟩
  · refine ⟨fun h ↦ absurd h (not_hasKvMinusIDecomp_of_odd 5 ⟨0, rfl⟩), ?_⟩
    rintro (h | h | h) <;> simp [Nat.ModEq] at h
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ kvMinusIDecomp_counterexample_v2.1⟩
  · constructor
    · intro h
      exact Or.inr (Or.inr (ness_kvMinusIDecomp_mod_thirty (by omega) h))
    · rintro (h | h | h)
      · omega
      · omega
      · exact hasKvMinusIDecomp_of_mod_thirty h

/-! ### Non-vacuity witnesses across all six residue classes modulo `180` -/

/-- Concrete joint instantiation of the Main Theorem across representatives of all six admissible
congruence classes modulo `180` (`12, 42, 72, 102, 132, 162`, plus `m = 1` families
`192, 222, 282`), together with genuine non-existence at `v = 6, 18, 24, 30`. -/
theorem nonvacuity_six_residue_classes :
    IsK2StarURD 12 5 1 6 ∧
    IsK2StarURD 42 5 1 24 ∧
    IsK2StarURD 72 5 1 42 ∧
    IsK2StarURD 102 5 1 60 ∧
    IsK2StarURD 132 5 1 78 ∧
    IsK2StarURD 162 5 1 96 ∧
    IsK2StarURD 192 5 1 114 ∧
    IsK2StarURD 222 5 1 132 ∧
    IsK2StarURD 282 5 1 168 ∧
    ¬ HasKvMinusIDecomp 5 6 ∧
    ¬ HasKvMinusIDecomp 5 18 ∧
    ¬ HasKvMinusIDecomp 5 24 ∧
    ¬ HasKvMinusIDecomp 5 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isK2StarURD_iff_mod_thirty (v := 12) (by decide)).mpr (by decide)
  · exact (isK2StarURD_iff_mod_thirty (v := 42) (by decide)).mpr (by decide)
  · exact (isK2StarURD_iff_mod_thirty (v := 72) (by decide)).mpr (by decide)
  · exact (isK2StarURD_iff_mod_thirty (v := 102) (by decide)).mpr (by decide)
  · exact (isK2StarURD_iff_mod_thirty (v := 132) (by decide)).mpr (by decide)
  · exact (isK2StarURD_iff_mod_thirty (v := 162) (by decide)).mpr (by decide)
  · exact (isK2StarURD_iff_mod_thirty (v := 192) (by decide)).mpr (by decide)
  · exact (isK2StarURD_iff_mod_thirty (v := 222) (by decide)).mpr (by decide)
  · exact (isK2StarURD_iff_mod_thirty (v := 282) (by decide)).mpr (by decide)
  · rw [exists_kvMinusI_fiveStarDecomp_iff_mod_thirty (by decide)]; decide
  · rw [exists_kvMinusI_fiveStarDecomp_iff_mod_thirty (by decide)]; decide
  · rw [exists_kvMinusI_fiveStarDecomp_iff_mod_thirty (by decide)]; decide
  · rw [exists_kvMinusI_fiveStarDecomp_iff_mod_thirty (by decide)]; decide

end Papers.arxiv_2312_09371
