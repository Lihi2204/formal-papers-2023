module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueliang Li, Yuan Si, "Rainbow and
   Gallai-Rado numbers involving binary function equations", arXiv:2311.11005,
   https://arxiv.org/abs/2311.11005. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11005.Defs
public import PaperLib.Combinatorics.Ramsey.PartitionRegular
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Combinatorics.Additive.SumFree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Regularity, Schur's and Rado's Theorems, and Rado, Rainbow, and Gallai--Rado Numbers

This module formalizes Section 1.1 and Section 1.2 of Xueliang Li and Yuan Si, *Rainbow and
Gallai--Rado numbers involving binary function equations* (`arXiv:2311.11005`,
`main.tex`): equation regularity, Schur's theorem and Rado's
single-equation theorem (via `PaperLib`), Rado numbers, graph rainbow and Gallai--Ramsey numbers,
equation rainbow numbers, Gallai--Rado numbers, and the paper's threshold/bound observations.

## Main declarations

- `Papers.arxiv_2311_11005.IsKRegular`, `IsRegular`, `schur_theorem`, `rado_theorem`,
  `IsRadoThreshold`, `HasRadoNumber`, `radoNumber`, and Rado-number bound criteria.
- `Papers.arxiv_2311_11005.HasRainbowCopy`, `HasMonoCopy`, `IsGraphRainbowThreshold`,
  `HasGraphRainbowNumber`, `graphRainbowNumber`, `IsGallaiRamseyThreshold`,
  `HasGallaiRamseyNumber`, `gallaiRamseyNumber`: graph rainbow and Gallai--Ramsey numbers.
- `Papers.arxiv_2311_11005.IsRainbowThreshold`, `HasRainbowNumber`, `rainbowNumber`,
  `IsGallaiRadoThreshold`, `HasGallaiRadoNumber`, `gallaiRadoNumber`, and rainbow / Gallai--Rado
  bound criteria.

## Source correspondence

Corresponds to Sections 1.1–1.2 of `main.tex`:
- `\label{Schur's theorem}` (`lines 71–73`): `schur_theorem`.
- `\label{Rado's theorem}` (`lines 81–83`): `rado_theorem` (with explicit nonzero-coefficient and
  nonempty-subset hypotheses).
- `\label{Def-Regularity}` (`lines 87–89`): `IsKRegular`, `IsRegular`.
- `\label{Def-Rado number}` (`lines 94–96`): `IsRadoThreshold`, `HasRadoNumber`, `radoNumber`.
- `\label{Obv-Rado number}` (`lines 100–102`): `le_radoNumber_of_not_hasMonoSol`,
  `radoNumber_le_of_forall_hasMonoSol`, `not_hasRadoNumber_of_not_hasMonoSolInf`.
- `\label{Def-rainbow number-graph}` (`lines 110–112`): `IsGraphRainbowThreshold`,
  `HasGraphRainbowNumber`, `graphRainbowNumber`.
- `\label{Def-rainbow number-equation}` (`lines 114–116`): `IsRainbowThreshold`,
  `HasRainbowNumber`, `rainbowNumber`.
- `\label{Obv-rainbow number}` (`lines 120–122`): `le_rainbowNumber_of_not_hasRainbowSol`,
  `rainbowNumber_le_of_forall_hasRainbowSol`.
- `\label{Def-Gallai-Ramsey number}` (`lines 126–129`): `IsGallaiRamseyThreshold`,
  `HasGallaiRamseyNumber`, `gallaiRamseyNumber`.
- `\label{Def-Gallai-Rado number}` (`lines 134–136`): `IsGallaiRadoThreshold`,
  `HasGallaiRadoNumber`, `gallaiRadoNumber`.
- `\label{Obv-Gallai-Rado number}` (`lines 140–142`): `le_gallaiRadoNumber_of_not`,
  `gallaiRadoNumber_le_of_forall`, `not_hasGallaiRadoNumber_of_inf`.

## Formalization Notes

None in this module (in `\label{Rado's theorem}`, the standard tacit hypotheses `I.Nonempty` and
`∀ i, a i ≠ 0` are made explicit).
-/

public section

namespace Papers.arxiv_2311_11005

/-! ### 1. Regularity, Schur's theorem, Rado's theorem, and Rado numbers -/

section RegularityAndRado

/-- An equation `E` is `k`-regular (`IsKRegular`) if every `k`-coloring `χ : ℕ+ → Fin k` admits a
monochromatic solution in `ℕ+` (equivalently, every exact `k`-coloring when `k ≥ 1`). -/
def IsKRegular {t : ℕ} (k : ℕ) (E : (Fin t → ℕ+) → Prop) : Prop :=
  ∀ χ : ℕ+ → Fin k, HasMonoSolInf E χ

/-- Definitional unfolding of `IsKRegular`. -/
theorem isKRegular_def {t : ℕ} (k : ℕ) (E : (Fin t → ℕ+) → Prop) :
    IsKRegular k E = (∀ χ : ℕ+ → Fin k, HasMonoSolInf E χ) := by rfl

@[simp, grind =] theorem isKRegular_iff {t : ℕ} {k : ℕ} {E : (Fin t → ℕ+) → Prop} :
    IsKRegular k E ↔ ∀ χ : ℕ+ → Fin k, HasMonoSolInf E χ := by rfl

/-- Equivalence between `k`-regularity over arbitrary `k`-colorings and over exact (surjective)
`k`-colorings for `k ≥ 1`. -/
theorem isKRegular_iff_surjective {t : ℕ} {k : ℕ} (hk : 1 ≤ k) {E : (Fin t → ℕ+) → Prop} :
    IsKRegular k E ↔ ∀ χ : ℕ+ → Fin k, Function.Surjective χ → HasMonoSolInf E χ := by
  refine ⟨fun h χ _ ↦ h χ, fun h χ ↦ ?_⟩
  obtain ⟨χ', hχ'_surj, hχ'_rel⟩ := exists_refine_exact_coloring_pnat χ
  obtain ⟨x, hx, c, hc⟩ := hasMonoSolInf_iff.mp (h χ' hχ'_surj)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact hasMonoSolInf_iff.mpr ⟨x, hx, ⟨0, hk⟩, fun i ↦ Fin.elim0 i⟩
  · refine hasMonoSolInf_iff.mpr ⟨x, hx, χ (x ⟨0, ht⟩), fun i ↦ ?_⟩
    have hxy := hχ'_rel (x i) (x ⟨0, ht⟩) ((hc i).trans (hc ⟨0, ht⟩).symm)
    rcases hxy with heq | hceq
    · rw [heq]
    · exact hceq

/-- An equation `E` is regular (`IsRegular`) if it is `k`-regular for every `k ≥ 1`. -/
def IsRegular {t : ℕ} (E : (Fin t → ℕ+) → Prop) : Prop :=
  ∀ k : ℕ, 1 ≤ k → IsKRegular k E

/-- Definitional unfolding of `IsRegular`. -/
theorem isRegular_def {t : ℕ} (E : (Fin t → ℕ+) → Prop) :
    IsRegular E = (∀ k : ℕ, 1 ≤ k → IsKRegular k E) := by rfl

@[simp, grind =] theorem isRegular_iff {t : ℕ} {E : (Fin t → ℕ+) → Prop} :
    IsRegular E ↔ ∀ k : ℕ, 1 ≤ k → IsKRegular k E := by rfl

private lemma le_schurBound (k : ℕ) : k ≤ Nat.schurBound k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.schurBound_succ]
    have hpos : 1 ≤ Nat.schurBound k := Nat.schurBound_pos k
    nlinarith

/-- **Schur's theorem**: for every `k ≥ 1`, there exists `S ≥ 1`
(with `k ≤ S`) such that every `k`-coloring of `[S]` contains a monochromatic solution of
`x + y = z`. -/
theorem schur_theorem (k : ℕ) (hk : 1 ≤ k) :
    ∃ S : ℕ, 1 ≤ S ∧ k ≤ S ∧ ∀ χ : IccOne S → Fin k, HasMonoSol S schurEq χ := by
  let S := Nat.schurBound k
  refine ⟨S, Nat.schurBound_pos k, le_schurBound k, fun χ ↦ ?_⟩
  let c : ℕ → Fin k := fun a ↦ if ha : 1 ≤ a ∧ a ≤ S then χ ⟨⟨a, ha.1⟩, ha.2⟩ else ⟨0, hk⟩
  obtain ⟨x, hx, y, hy, z, hz, hadd, hxy, hyz⟩ :=
    Nat.exists_monochromatic_add_le_schurBound k c
  obtain ⟨hx1, hxS⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hy1, hyS⟩ := Finset.mem_Icc.mp hy
  obtain ⟨hz1, hzS⟩ := Finset.mem_Icc.mp hz
  refine hasMonoSol_iff.mpr
    ⟨![⟨⟨x, hx1⟩, hxS⟩, ⟨⟨y, hy1⟩, hyS⟩, ⟨⟨z, hz1⟩, hzS⟩], ?_, c x, fun i ↦ ?_⟩
  · simpa [schurEq_iff] using hadd
  · have hc_x : χ ⟨⟨x, hx1⟩, hxS⟩ = c x := by
      dsimp only [c]
      split_ifs with hcond
      · rfl
      · exact absurd ⟨hx1, hxS⟩ hcond
    have hc_y : χ ⟨⟨y, hy1⟩, hyS⟩ = c y := by
      dsimp only [c]
      split_ifs with hcond
      · rfl
      · exact absurd ⟨hy1, hyS⟩ hcond
    have hc_z : χ ⟨⟨z, hz1⟩, hzS⟩ = c z := by
      dsimp only [c]
      split_ifs with hcond
      · rfl
      · exact absurd ⟨hz1, hzS⟩ hcond
    fin_cases i
    · exact hc_x
    · exact hc_y.trans hxy.symm
    · exact hc_z.trans (hyz.symm.trans hxy.symm)

/-- In particular, Schur's equation `x + y = z` is regular. -/
theorem isRegular_schurEq : IsRegular schurEq := by
  intro k hk χ
  obtain ⟨S, _, _, hS⟩ := schur_theorem k hk
  exact (hS (fun z ↦ χ z.val)).to_inf

/-- **Rado's theorem** (`\label{Rado's theorem}`, for nonzero coefficients): for `n ≥ 1` and nonzero
integer coefficients `a : Fin n → ℤ`, the homogeneous linear equation `∑ i, a i * x_i = 0` is
regular iff there exists a nonempty subset `I ⊆ [n]` with `∑ i ∈ I, a i = 0`. -/
theorem rado_theorem {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℤ} (ha : ∀ i : Fin n, a i ≠ 0) :
    IsRegular (homLinearEq a) ↔ ∃ I : Finset (Fin n), I.Nonempty ∧ ∑ i ∈ I, a i = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Matrix.isPartitionRegular_singleEqMatrix_iff_exists_sum_eq_zero ha,
    Matrix.isPartitionRegular_iff_forall_fin]
  constructor
  · intro hreg k hk c
    obtain ⟨x, hx, i, hi⟩ := hasMonoSolInf_iff.mp (hreg k hk c)
    refine ⟨x, Matrix.isMonoVec_iff.mpr ⟨i, hi⟩, ?_⟩
    rw [Matrix.singleEqMatrix_mulVec_eq_zero_iff]
    simpa [homLinearEq_iff] using hx
  · intro hpr k hk c
    obtain ⟨x, hmono, hx⟩ := hpr k hk c
    obtain ⟨i, hi⟩ := Matrix.isMonoVec_iff.mp hmono
    rw [Matrix.singleEqMatrix_mulVec_eq_zero_iff] at hx
    exact hasMonoSolInf_iff.mpr ⟨x, by simpa [homLinearEq_iff] using hx, i, hi⟩

/-- `N` is a `k`-Rado threshold for equation `E` if `1 ≤ k`, `1 ≤ N`, `k ≤ N` (so exact
`k`-colorings of `[N]` exist), and every exact `k`-coloring of `[N]` contains a monochromatic
solution of `E`. -/
def IsRadoThreshold {t : ℕ} (N k : ℕ) (E : (Fin t → ℕ+) → Prop) : Prop :=
  1 ≤ k ∧ 1 ≤ N ∧ k ≤ N ∧ ∀ χ : IccOne N → Fin k, Function.Surjective χ → HasMonoSol N E χ

/-- Definitional unfolding of `IsRadoThreshold`. -/
theorem isRadoThreshold_def {t : ℕ} (N k : ℕ) (E : (Fin t → ℕ+) → Prop) :
    IsRadoThreshold N k E =
      (1 ≤ k ∧ 1 ≤ N ∧ k ≤ N ∧
        ∀ χ : IccOne N → Fin k, Function.Surjective χ → HasMonoSol N E χ) := by
  rfl

@[simp, grind =] theorem isRadoThreshold_iff {t : ℕ} {N k : ℕ}
    {E : (Fin t → ℕ+) → Prop} :
    IsRadoThreshold N k E ↔
      1 ≤ k ∧ 1 ≤ N ∧ k ≤ N ∧
        ∀ χ : IccOne N → Fin k, Function.Surjective χ → HasMonoSol N E χ := by
  rfl

/-- An equation `E` admits a `k`-Rado number (`HasRadoNumber`) if some `N` satisfies
`IsRadoThreshold N k E`. -/
def HasRadoNumber {t : ℕ} (k : ℕ) (E : (Fin t → ℕ+) → Prop) : Prop :=
  ∃ N : ℕ, IsRadoThreshold N k E

/-- Definitional unfolding of `HasRadoNumber`. -/
theorem hasRadoNumber_def {t : ℕ} (k : ℕ) (E : (Fin t → ℕ+) → Prop) :
    HasRadoNumber k E = (∃ N : ℕ, IsRadoThreshold N k E) := by rfl

@[simp, grind =] theorem hasRadoNumber_iff {t : ℕ} {k : ℕ} {E : (Fin t → ℕ+) → Prop} :
    HasRadoNumber k E ↔ ∃ N : ℕ, IsRadoThreshold N k E := by rfl

/-- The Rado number `R_k(E)`, defined as the least `N` satisfying
`IsRadoThreshold N k E` (returning `0` if `HasRadoNumber k E` does not hold). -/
noncomputable def radoNumber {t : ℕ} (k : ℕ) (E : (Fin t → ℕ+) → Prop) : ℕ :=
  sInf {N : ℕ | IsRadoThreshold N k E}

/-- Definitional unfolding of `radoNumber`. -/
theorem radoNumber_def {t : ℕ} (k : ℕ) (E : (Fin t → ℕ+) → Prop) :
    radoNumber k E = sInf {N : ℕ | IsRadoThreshold N k E} := by rfl

/-- For `1 ≤ k`, `1 ≤ N`, and `k ≤ N`, `IsRadoThreshold N k E` is equivalent to every arbitrary
`k`-coloring of `[N]` containing a monochromatic solution of `E`. -/
theorem isRadoThreshold_iff_forall {t : ℕ} {N k : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (hkn : k ≤ N)
    {E : (Fin t → ℕ+) → Prop} :
    IsRadoThreshold N k E ↔ ∀ χ : IccOne N → Fin k, HasMonoSol N E χ := by
  rw [isRadoThreshold_iff]
  refine ⟨fun h χ ↦ ?_, fun h ↦ ⟨hk, hN, hkn, fun χ _ ↦ h χ⟩⟩
  obtain ⟨χ', hχ'_surj, hχ'_rel⟩ := exists_refine_exact_coloring hkn χ
  obtain ⟨x, hx, c, hc⟩ := hasMonoSol_iff.mp (h.2.2.2 χ' hχ'_surj)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : Nonempty (Fin k) := ⟨χ ⟨⟨1, Nat.zero_lt_one⟩, hN⟩⟩
    exact hasMonoSol_iff.mpr ⟨x, hx, Classical.arbitrary (Fin k), fun i ↦ Fin.elim0 i⟩
  · refine hasMonoSol_iff.mpr ⟨x, hx, χ (x ⟨0, ht⟩), fun i ↦ ?_⟩
    rcases hχ'_rel (x i) (x ⟨0, ht⟩) ((hc i).trans (hc ⟨0, ht⟩).symm) with heq | hceq
    · rw [heq]
    · exact hceq

/-- Monotonicity of `IsRadoThreshold`: if `M ≤ N` and `IsRadoThreshold M k E`, then
`IsRadoThreshold N k E`. -/
theorem IsRadoThreshold.mono_le {t : ℕ} {M N k : ℕ} (hMN : M ≤ N) {E : (Fin t → ℕ+) → Prop}
    (hM : IsRadoThreshold M k E) : IsRadoThreshold N k E := by
  have hM' := isRadoThreshold_iff.mp hM
  have hk1 : 1 ≤ k := hM'.1
  have hM1 : 1 ≤ M := hM'.2.1
  have hkM : k ≤ M := hM'.2.2.1
  rw [isRadoThreshold_iff_forall hk1 (le_trans hM1 hMN) (le_trans hkM hMN)]
  intro χ
  have hsub := (isRadoThreshold_iff_forall hk1 hM1 hkM).mp hM (fun z ↦ χ (iccOneCastLE hMN z))
  exact hsub.mono_le hMN

/-- Attainment of `radoNumber` whenever `HasRadoNumber k E` holds. -/
theorem isRadoThreshold_radoNumber {t : ℕ} {k : ℕ} {E : (Fin t → ℕ+) → Prop}
    (h : HasRadoNumber k E) : IsRadoThreshold (radoNumber k E) k E :=
  Nat.sInf_mem (s := {N : ℕ | IsRadoThreshold N k E}) (hasRadoNumber_iff.mp h)

/-- Upper-bound characterization of `radoNumber`. -/
theorem radoNumber_le_iff {t : ℕ} {N k : ℕ} {E : (Fin t → ℕ+) → Prop}
    (h : HasRadoNumber k E) : radoNumber k E ≤ N ↔ IsRadoThreshold N k E :=
  ⟨fun hle ↦ (isRadoThreshold_radoNumber h).mono_le hle, fun hN ↦ Nat.sInf_le hN⟩

/-- First part of Observation `\label{Obv-Rado number}`: an exact `k`-coloring of `[n - 1]`
without a monochromatic solution of `E` yields `n ≤ R_k(E)` (when `R_k(E)` exists). -/
theorem le_radoNumber_of_not_hasMonoSol {t : ℕ} {n k : ℕ} {E : (Fin t → ℕ+) → Prop}
    (h : HasRadoNumber k E) (χ : IccOne (n - 1) → Fin k) (hχ : Function.Surjective χ)
    (hno : ¬ HasMonoSol (n - 1) E χ) : n ≤ radoNumber k E := by
  have hT := isRadoThreshold_radoNumber h
  by_contra hlt
  have hle : radoNumber k E ≤ n - 1 := by omega
  have hN := isRadoThreshold_iff.mp (hT.mono_le hle)
  exact hno (hN.2.2.2 χ hχ)

/-- Second part of Observation `\label{Obv-Rado number}`: if `1 ≤ k`, `1 ≤ n`, `k ≤ n`, and every
exact `k`-coloring of `[n]` contains a monochromatic solution of `E`, then `HasRadoNumber k E` and
`R_k(E) ≤ n`. -/
theorem radoNumber_le_of_forall_hasMonoSol {t : ℕ} {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hkn : k ≤ n) {E : (Fin t → ℕ+) → Prop}
    (h : ∀ χ : IccOne n → Fin k, Function.Surjective χ → HasMonoSol n E χ) :
    HasRadoNumber k E ∧ radoNumber k E ≤ n :=
  ⟨hasRadoNumber_iff.mpr ⟨n, isRadoThreshold_iff.mpr ⟨hk, hn, hkn, h⟩⟩,
    Nat.sInf_le (isRadoThreshold_iff.mpr ⟨hk, hn, hkn, h⟩)⟩

/-- Third part of Observation `\label{Obv-Rado number}`: a `k`-coloring (in particular, an exact
`k`-coloring) of `ℕ+` without a monochromatic solution of `E` implies `¬ HasRadoNumber k E`. -/
theorem not_hasRadoNumber_of_not_hasMonoSolInf {t : ℕ} {k : ℕ} {E : (Fin t → ℕ+) → Prop}
    (χ : ℕ+ → Fin k) (hno : ¬ HasMonoSolInf E χ) : ¬ HasRadoNumber k E := by
  intro hhas
  rcases hasRadoNumber_iff.mp hhas with ⟨N, hN⟩
  rcases isRadoThreshold_iff.mp hN with ⟨hk1, hN1, hkN, hN2⟩
  have hforall :=
    (isRadoThreshold_iff_forall hk1 hN1 hkN).mp (isRadoThreshold_iff.mpr ⟨hk1, hN1, hkN, hN2⟩)
  exact hno (hforall (fun z ↦ χ z.val)).to_inf

end RegularityAndRado

/-! ### 2. Graph Rainbow Numbers and Gallai--Ramsey Numbers -/

section GraphRainbowAndGallaiRamsey

/-- An edge labeling `C : TopEdgeLabeling (Fin n) κ` of `K_n` contains a rainbow copy of `G`
when a copy `f : SimpleGraph.Copy G ⊤` maps distinct edges of `G` to distinct colors. -/
def HasRainbowCopy {W : Type*} {n : ℕ} {κ : Type*} (G : SimpleGraph W)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) κ) : Prop :=
  ∃ f : SimpleGraph.Copy G (⊤ : SimpleGraph (Fin n)),
    ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
        C.get (f u₁) (f v₁) (f.toHom.map_adj h₁) ≠ C.get (f u₂) (f v₂) (f.toHom.map_adj h₂)

/-- Definitional unfolding of `HasRainbowCopy`. -/
theorem hasRainbowCopy_def {W : Type*} {n : ℕ} {κ : Type*} (G : SimpleGraph W)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) κ) :
    HasRainbowCopy G C =
      (∃ f : SimpleGraph.Copy G (⊤ : SimpleGraph (Fin n)),
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) →
            C.get (f u₁) (f v₁) (f.toHom.map_adj h₁) ≠
              C.get (f u₂) (f v₂) (f.toHom.map_adj h₂)) := by rfl

@[simp, grind =] theorem hasRainbowCopy_iff {W : Type*} {n : ℕ} {κ : Type*}
    {G : SimpleGraph W} {C : SimpleGraph.TopEdgeLabeling (Fin n) κ} :
    HasRainbowCopy G C ↔
      ∃ f : SimpleGraph.Copy G (⊤ : SimpleGraph (Fin n)),
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) →
            C.get (f u₁) (f v₁) (f.toHom.map_adj h₁) ≠
              C.get (f u₂) (f v₂) (f.toHom.map_adj h₂) := by rfl

/-- An edge coloring `C : TopEdgeLabeling (Fin n) κ` contains a monochromatic copy of `H` if some
color `c : κ` and copy `f : SimpleGraph.Copy H ⊤` assign color `c` to every edge of `H`. -/
def HasMonoCopy {W : Type*} {n : ℕ} {κ : Type*} (H : SimpleGraph W)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) κ) : Prop :=
  ∃ (c : κ) (f : SimpleGraph.Copy H (⊤ : SimpleGraph (Fin n))),
    ∀ ⦃u v : W⦄ (h : H.Adj u v), C.get (f u) (f v) (f.toHom.map_adj h) = c

/-- Definitional unfolding of `HasMonoCopy`. -/
theorem hasMonoCopy_def {W : Type*} {n : ℕ} {κ : Type*} (H : SimpleGraph W)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) κ) :
    HasMonoCopy H C =
      (∃ (c : κ) (f : SimpleGraph.Copy H (⊤ : SimpleGraph (Fin n))),
        ∀ ⦃u v : W⦄ (h : H.Adj u v), C.get (f u) (f v) (f.toHom.map_adj h) = c) := by rfl

@[simp, grind =] theorem hasMonoCopy_iff {W : Type*} {n : ℕ} {κ : Type*}
    {H : SimpleGraph W} {C : SimpleGraph.TopEdgeLabeling (Fin n) κ} :
    HasMonoCopy H C ↔
      ∃ (c : κ) (f : SimpleGraph.Copy H (⊤ : SimpleGraph (Fin n))),
        ∀ ⦃u v : W⦄ (h : H.Adj u v), C.get (f u) (f v) (f.toHom.map_adj h) = c := by rfl

/-- `k` is a rainbow edge-coloring threshold for `G` on `K_n` if `1 ≤ k`, exact `k`-edge-colorings
of `K_n` exist (`k ≤ n.choose 2`), and every exact `k`-edge-coloring of `K_n` contains a rainbow
copy of `G`. -/
def IsGraphRainbowThreshold {W : Type*} (n k : ℕ) (G : SimpleGraph W) : Prop :=
  1 ≤ k ∧ k ≤ n.choose 2 ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
    (∀ c : Fin k, ∃ e : (⊤ : SimpleGraph (Fin n)).edgeSet, C e = c) → HasRainbowCopy G C

/-- Definitional unfolding of `IsGraphRainbowThreshold`. -/
theorem isGraphRainbowThreshold_def {W : Type*} (n k : ℕ) (G : SimpleGraph W) :
    IsGraphRainbowThreshold n k G =
      (1 ≤ k ∧ k ≤ n.choose 2 ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        (∀ c : Fin k, ∃ e : (⊤ : SimpleGraph (Fin n)).edgeSet, C e = c) →
          HasRainbowCopy G C) := by rfl

@[simp, grind =] theorem isGraphRainbowThreshold_iff {W : Type*} {n k : ℕ} {G : SimpleGraph W} :
    IsGraphRainbowThreshold n k G ↔
      1 ≤ k ∧ k ≤ n.choose 2 ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        (∀ c : Fin k, ∃ e : (⊤ : SimpleGraph (Fin n)).edgeSet, C e = c) →
          HasRainbowCopy G C := by rfl

/-- `G` admits a graph rainbow number on `K_n`. -/
def HasGraphRainbowNumber {W : Type*} (n : ℕ) (G : SimpleGraph W) : Prop :=
  ∃ k : ℕ, IsGraphRainbowThreshold n k G

/-- Definitional unfolding of `HasGraphRainbowNumber`. -/
theorem hasGraphRainbowNumber_def {W : Type*} (n : ℕ) (G : SimpleGraph W) :
    HasGraphRainbowNumber n G = (∃ k : ℕ, IsGraphRainbowThreshold n k G) := by rfl

@[simp, grind =] theorem hasGraphRainbowNumber_iff {W : Type*} {n : ℕ} {G : SimpleGraph W} :
    HasGraphRainbowNumber n G ↔ ∃ k : ℕ, IsGraphRainbowThreshold n k G := by rfl

/-- The graph rainbow number `rb(n, G)`: the minimum `k`
such that every exact `k`-edge-coloring of `K_n` contains a rainbow subgraph `G` (returning `0` if
none exists). -/
noncomputable def graphRainbowNumber {W : Type*} (n : ℕ) (G : SimpleGraph W) : ℕ :=
  sInf {k : ℕ | IsGraphRainbowThreshold n k G}

/-- Definitional unfolding of `graphRainbowNumber`. -/
theorem graphRainbowNumber_def {W : Type*} (n : ℕ) (G : SimpleGraph W) :
    graphRainbowNumber n G = sInf {k : ℕ | IsGraphRainbowThreshold n k G} := by rfl

/-- `N` is a `k`-color Gallai--Ramsey threshold for `(G, H)` if `1 ≤ k`, `1 ≤ N`,
`k ≤ N.choose 2`, and for all `n ≥ N`, every exact `k`-edge-colored `K_n` contains either a
rainbow `G` or a monochromatic `H`. -/
def IsGallaiRamseyThreshold {W₁ W₂ : Type*} (N k : ℕ) (G : SimpleGraph W₁)
    (H : SimpleGraph W₂) : Prop :=
  1 ≤ k ∧ 1 ≤ N ∧ k ≤ N.choose 2 ∧ ∀ n : ℕ, N ≤ n →
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      (∀ c : Fin k, ∃ e : (⊤ : SimpleGraph (Fin n)).edgeSet, C e = c) →
        HasRainbowCopy G C ∨ HasMonoCopy H C

/-- Definitional unfolding of `IsGallaiRamseyThreshold`. -/
theorem isGallaiRamseyThreshold_def {W₁ W₂ : Type*} (N k : ℕ) (G : SimpleGraph W₁)
    (H : SimpleGraph W₂) :
    IsGallaiRamseyThreshold N k G H =
      (1 ≤ k ∧ 1 ≤ N ∧ k ≤ N.choose 2 ∧ ∀ n : ℕ, N ≤ n →
        ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          (∀ c : Fin k, ∃ e : (⊤ : SimpleGraph (Fin n)).edgeSet, C e = c) →
            HasRainbowCopy G C ∨ HasMonoCopy H C) := by rfl

@[simp, grind =] theorem isGallaiRamseyThreshold_iff {W₁ W₂ : Type*} {N k : ℕ}
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} :
    IsGallaiRamseyThreshold N k G H ↔
      1 ≤ k ∧ 1 ≤ N ∧ k ≤ N.choose 2 ∧ ∀ n : ℕ, N ≤ n →
        ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
          (∀ c : Fin k, ∃ e : (⊤ : SimpleGraph (Fin n)).edgeSet, C e = c) →
            HasRainbowCopy G C ∨ HasMonoCopy H C := by rfl

/-- Existence of the Gallai--Ramsey number `gr_k(G : H)`. -/
def HasGallaiRamseyNumber {W₁ W₂ : Type*} (k : ℕ) (G : SimpleGraph W₁)
    (H : SimpleGraph W₂) : Prop :=
  ∃ N : ℕ, IsGallaiRamseyThreshold N k G H

/-- Definitional unfolding of `HasGallaiRamseyNumber`. -/
theorem hasGallaiRamseyNumber_def {W₁ W₂ : Type*} (k : ℕ) (G : SimpleGraph W₁)
    (H : SimpleGraph W₂) :
    HasGallaiRamseyNumber k G H = (∃ N : ℕ, IsGallaiRamseyThreshold N k G H) := by rfl

@[simp, grind =] theorem hasGallaiRamseyNumber_iff {W₁ W₂ : Type*} {k : ℕ}
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} :
    HasGallaiRamseyNumber k G H ↔ ∃ N : ℕ, IsGallaiRamseyThreshold N k G H := by rfl

/-- The Gallai--Ramsey number `gr_k(G : H)`, defined as
the minimum threshold `N` satisfying `IsGallaiRamseyThreshold N k G H` (returning `0` if none
exists). -/
noncomputable def gallaiRamseyNumber {W₁ W₂ : Type*} (k : ℕ) (G : SimpleGraph W₁)
    (H : SimpleGraph W₂) : ℕ :=
  sInf {N : ℕ | IsGallaiRamseyThreshold N k G H}

/-- Definitional unfolding of `gallaiRamseyNumber`. -/
theorem gallaiRamseyNumber_def {W₁ W₂ : Type*} (k : ℕ) (G : SimpleGraph W₁)
    (H : SimpleGraph W₂) :
    gallaiRamseyNumber k G H = sInf {N : ℕ | IsGallaiRamseyThreshold N k G H} := by rfl

end GraphRainbowAndGallaiRamsey

/-! ### 3. Equation Rainbow Numbers and Gallai--Rado Numbers -/

section RainbowAndGallaiRado

/-- `k` is a rainbow threshold for equation `E` on `[n]` if `1 ≤ k ≤ n` (so exact `k`-colorings
of `[n]` exist) and every exact `k`-coloring of `[n]` contains a rainbow solution of `E`. -/
def IsRainbowThreshold {t : ℕ} (n k : ℕ) (E : (Fin t → ℕ+) → Prop) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ ∀ χ : IccOne n → Fin k, Function.Surjective χ → HasRainbowSol n E χ

/-- Definitional unfolding of `IsRainbowThreshold`. -/
theorem isRainbowThreshold_def {t : ℕ} (n k : ℕ) (E : (Fin t → ℕ+) → Prop) :
    IsRainbowThreshold n k E =
      (1 ≤ k ∧ k ≤ n ∧ ∀ χ : IccOne n → Fin k, Function.Surjective χ → HasRainbowSol n E χ) :=
  by rfl

@[simp, grind =] theorem isRainbowThreshold_iff {t : ℕ} {n k : ℕ}
    {E : (Fin t → ℕ+) → Prop} :
    IsRainbowThreshold n k E ↔
      1 ≤ k ∧ k ≤ n ∧ ∀ χ : IccOne n → Fin k, Function.Surjective χ → HasRainbowSol n E χ :=
  by rfl

/-- An equation `E` admits a rainbow number on `[n]`. -/
def HasRainbowNumber {t : ℕ} (n : ℕ) (E : (Fin t → ℕ+) → Prop) : Prop :=
  ∃ k : ℕ, IsRainbowThreshold n k E

/-- Definitional unfolding of `HasRainbowNumber`. -/
theorem hasRainbowNumber_def {t : ℕ} (n : ℕ) (E : (Fin t → ℕ+) → Prop) :
    HasRainbowNumber n E = (∃ k : ℕ, IsRainbowThreshold n k E) := by rfl

@[simp, grind =] theorem hasRainbowNumber_iff {t : ℕ} {n : ℕ} {E : (Fin t → ℕ+) → Prop} :
    HasRainbowNumber n E ↔ ∃ k : ℕ, IsRainbowThreshold n k E := by rfl

/-- The rainbow number `rb([n], E)`, defined as the
minimum `k` such that every exact `k`-coloring of `[n]` admits a rainbow solution of `E`
(returning `0` if none exists). -/
noncomputable def rainbowNumber {t : ℕ} (n : ℕ) (E : (Fin t → ℕ+) → Prop) : ℕ :=
  sInf {k : ℕ | IsRainbowThreshold n k E}

/-- Definitional unfolding of `rainbowNumber`. -/
theorem rainbowNumber_def {t : ℕ} (n : ℕ) (E : (Fin t → ℕ+) → Prop) :
    rainbowNumber n E = sInf {k : ℕ | IsRainbowThreshold n k E} := by rfl

/-- Attainment of `rainbowNumber` whenever `HasRainbowNumber n E` holds. -/
theorem isRainbowThreshold_rainbowNumber {t : ℕ} {n : ℕ} {E : (Fin t → ℕ+) → Prop}
    (h : HasRainbowNumber n E) : IsRainbowThreshold n (rainbowNumber n E) E :=
  Nat.sInf_mem (s := {k : ℕ | IsRainbowThreshold n k E}) (hasRainbowNumber_iff.mp h)

/-- Upward monotonicity of `IsRainbowThreshold` in `k₁ ≤ k₂ ≤ n`: if every exact `k₁`-coloring
of `[n]` yields a rainbow solution of `E`, then so does every exact `k₂`-coloring of `[n]`. -/
theorem IsRainbowThreshold.mono_le {t : ℕ} {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂n : k₂ ≤ n)
    {E : (Fin t → ℕ+) → Prop} (h₁ : IsRainbowThreshold n k₁ E) :
    IsRainbowThreshold n k₂ E := by
  rcases isRainbowThreshold_iff.mp h₁ with ⟨h1, _, hsol⟩
  refine isRainbowThreshold_iff.mpr ⟨le_trans h1 hk, hk₂n, fun χ hχ ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_surj_fin_of_le h1 hk
  obtain ⟨x, hx, hinj⟩ := hasRainbowSol_iff.mp (hsol (g ∘ χ) (hg.comp hχ))
  exact hasRainbowSol_iff.mpr ⟨x, hx, fun i j hij ↦ hinj (congrArg g hij)⟩

/-- Upper-bound characterization of `rainbowNumber`. -/
theorem rainbowNumber_le_iff {t : ℕ} {n k : ℕ} (hkn : k ≤ n) {E : (Fin t → ℕ+) → Prop}
    (h : HasRainbowNumber n E) :
    rainbowNumber n E ≤ k ↔ IsRainbowThreshold n k E :=
  ⟨fun hle ↦ (isRainbowThreshold_rainbowNumber h).mono_le hle hkn, fun hk ↦ Nat.sInf_le hk⟩

/-- First part of Observation `\label{Obv-rainbow number}`: if `HasRainbowNumber n E` and there
exists an exact `(k - 1)`-coloring of `[n]` (`k ≥ 1`) with no rainbow solution of `E`, then
`k ≤ rb([n], E)`. -/
theorem le_rainbowNumber_of_not_hasRainbowSol {t : ℕ} {n k : ℕ} (hk : 1 ≤ k)
    {E : (Fin t → ℕ+) → Prop} (h : HasRainbowNumber n E)
    (χ : IccOne n → Fin (k - 1)) (hχ : Function.Surjective χ) (hno : ¬ HasRainbowSol n E χ) :
    k ≤ rainbowNumber n E := by
  have hT := isRainbowThreshold_rainbowNumber h
  by_contra hlt
  have hle : rainbowNumber n E ≤ k - 1 := by omega
  have hkn : k - 1 ≤ n := le_of_surjective_iccOne hχ
  have hsub := isRainbowThreshold_iff.mp (hT.mono_le hle hkn)
  exact hno (hsub.2.2 χ hχ)

/-- Second part of Observation `\label{Obv-rainbow number}`: if `1 ≤ k ≤ n` and every exact
`k`-coloring of `[n]` has a rainbow solution of `E`, then `HasRainbowNumber n E` and
`rb([n], E) ≤ k`. -/
theorem rainbowNumber_le_of_forall_hasRainbowSol {t : ℕ} {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {E : (Fin t → ℕ+) → Prop}
    (h : ∀ χ : IccOne n → Fin k, Function.Surjective χ → HasRainbowSol n E χ) :
    HasRainbowNumber n E ∧ rainbowNumber n E ≤ k :=
  ⟨hasRainbowNumber_iff.mpr ⟨k, isRainbowThreshold_iff.mpr ⟨hk, hkn, h⟩⟩,
    Nat.sInf_le (isRainbowThreshold_iff.mpr ⟨hk, hkn, h⟩)⟩

/-- `N` is a `k`-color Gallai--Rado threshold for `(E₁, E₂)` if `1 ≤ k`, `1 ≤ N`, `k ≤ N` (so
exact `k`-colorings exist on `[n]` for all `n ≥ N`), and for every `n ≥ N`, every exact
`k`-coloring of `[n]` admits either a rainbow solution of `E₁` or a monochromatic solution of
`E₂`. -/
def IsGallaiRadoThreshold {t₁ t₂ : ℕ} (N k : ℕ) (E₁ : (Fin t₁ → ℕ+) → Prop)
    (E₂ : (Fin t₂ → ℕ+) → Prop) : Prop :=
  1 ≤ k ∧ 1 ≤ N ∧ k ≤ N ∧ ∀ n : ℕ, N ≤ n →
    ∀ χ : IccOne n → Fin k, Function.Surjective χ → HasRainbowSol n E₁ χ ∨ HasMonoSol n E₂ χ

/-- Definitional unfolding of `IsGallaiRadoThreshold`. -/
theorem isGallaiRadoThreshold_def {t₁ t₂ : ℕ} (N k : ℕ) (E₁ : (Fin t₁ → ℕ+) → Prop)
    (E₂ : (Fin t₂ → ℕ+) → Prop) :
    IsGallaiRadoThreshold N k E₁ E₂ =
      (1 ≤ k ∧ 1 ≤ N ∧ k ≤ N ∧ ∀ n : ℕ, N ≤ n →
        ∀ χ : IccOne n → Fin k, Function.Surjective χ →
          HasRainbowSol n E₁ χ ∨ HasMonoSol n E₂ χ) := by rfl

@[simp, grind =] theorem isGallaiRadoThreshold_iff {t₁ t₂ : ℕ} {N k : ℕ}
    {E₁ : (Fin t₁ → ℕ+) → Prop} {E₂ : (Fin t₂ → ℕ+) → Prop} :
    IsGallaiRadoThreshold N k E₁ E₂ ↔
      1 ≤ k ∧ 1 ≤ N ∧ k ≤ N ∧ ∀ n : ℕ, N ≤ n →
        ∀ χ : IccOne n → Fin k, Function.Surjective χ →
          HasRainbowSol n E₁ χ ∨ HasMonoSol n E₂ χ := by rfl

/-- Existence predicate for the Gallai--Rado number `GR_k(E₁ : E₂)`. -/
def HasGallaiRadoNumber {t₁ t₂ : ℕ} (k : ℕ) (E₁ : (Fin t₁ → ℕ+) → Prop)
    (E₂ : (Fin t₂ → ℕ+) → Prop) : Prop :=
  ∃ N : ℕ, IsGallaiRadoThreshold N k E₁ E₂

/-- Definitional unfolding of `HasGallaiRadoNumber`. -/
theorem hasGallaiRadoNumber_def {t₁ t₂ : ℕ} (k : ℕ) (E₁ : (Fin t₁ → ℕ+) → Prop)
    (E₂ : (Fin t₂ → ℕ+) → Prop) :
    HasGallaiRadoNumber k E₁ E₂ = (∃ N : ℕ, IsGallaiRadoThreshold N k E₁ E₂) := by rfl

@[simp, grind =] theorem hasGallaiRadoNumber_iff {t₁ t₂ : ℕ} {k : ℕ}
    {E₁ : (Fin t₁ → ℕ+) → Prop} {E₂ : (Fin t₂ → ℕ+) → Prop} :
    HasGallaiRadoNumber k E₁ E₂ ↔ ∃ N : ℕ, IsGallaiRadoThreshold N k E₁ E₂ := by rfl

/-- The Gallai--Rado number `GR_k(E₁ : E₂)`, defined as the
minimum `N` satisfying `IsGallaiRadoThreshold N k E₁ E₂` (returning `0` if none exists). -/
noncomputable def gallaiRadoNumber {t₁ t₂ : ℕ} (k : ℕ) (E₁ : (Fin t₁ → ℕ+) → Prop)
    (E₂ : (Fin t₂ → ℕ+) → Prop) : ℕ :=
  sInf {N : ℕ | IsGallaiRadoThreshold N k E₁ E₂}

/-- Definitional unfolding of `gallaiRadoNumber`. -/
theorem gallaiRadoNumber_def {t₁ t₂ : ℕ} (k : ℕ) (E₁ : (Fin t₁ → ℕ+) → Prop)
    (E₂ : (Fin t₂ → ℕ+) → Prop) :
    gallaiRadoNumber k E₁ E₂ = sInf {N : ℕ | IsGallaiRadoThreshold N k E₁ E₂} := by rfl

/-- Monotonicity of `IsGallaiRadoThreshold` in `M ≤ N`. -/
theorem IsGallaiRadoThreshold.mono_le {t₁ t₂ : ℕ} {M N k : ℕ} (hMN : M ≤ N)
    {E₁ : (Fin t₁ → ℕ+) → Prop} {E₂ : (Fin t₂ → ℕ+) → Prop}
    (hM : IsGallaiRadoThreshold M k E₁ E₂) : IsGallaiRadoThreshold N k E₁ E₂ := by
  rcases isGallaiRadoThreshold_iff.mp hM with ⟨hk1, h1, hk, hall⟩
  exact isGallaiRadoThreshold_iff.mpr
    ⟨hk1, le_trans h1 hMN, le_trans hk hMN, fun n hn ↦ hall n (le_trans hMN hn)⟩

/-- Attainment of `gallaiRadoNumber` whenever `HasGallaiRadoNumber k E₁ E₂` holds. -/
theorem isGallaiRadoThreshold_gallaiRadoNumber {t₁ t₂ : ℕ} {k : ℕ}
    {E₁ : (Fin t₁ → ℕ+) → Prop} {E₂ : (Fin t₂ → ℕ+) → Prop}
    (h : HasGallaiRadoNumber k E₁ E₂) :
    IsGallaiRadoThreshold (gallaiRadoNumber k E₁ E₂) k E₁ E₂ :=
  Nat.sInf_mem (s := {N : ℕ | IsGallaiRadoThreshold N k E₁ E₂}) (hasGallaiRadoNumber_iff.mp h)

/-- If every (not necessarily exact) `k`-coloring of `[N]` avoids failing both `E₁` and `E₂`, then
`IsGallaiRadoThreshold N k E₁ E₂` holds (`1 ≤ k`, `1 ≤ N`, `k ≤ N`). -/
theorem isGallaiRadoThreshold_of_forall {t₁ t₂ : ℕ} {N k : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hkN : k ≤ N) {E₁ : (Fin t₁ → ℕ+) → Prop} {E₂ : (Fin t₂ → ℕ+) → Prop}
    (h : ∀ χ : IccOne N → Fin k, HasRainbowSol N E₁ χ ∨ HasMonoSol N E₂ χ) :
    IsGallaiRadoThreshold N k E₁ E₂ :=
  isGallaiRadoThreshold_iff.mpr ⟨hk, hN, hkN, fun _ hn χ _ ↦
    (h (fun z ↦ χ (iccOneCastLE hn z))).elim
      (fun hr ↦ Or.inl (hr.mono_le hn))
      (fun hm ↦ Or.inr (hm.mono_le hn))⟩

/-- First part of Observation `\label{Obv-Gallai-Rado number}`: an exact `k`-coloring of `[N - 1]`
with neither a rainbow solution of `E₁` nor a monochromatic solution of `E₂` yields
`N ≤ GR_k(E₁ : E₂)` (when `GR_k(E₁ : E₂)` exists). -/
theorem le_gallaiRadoNumber_of_not {t₁ t₂ : ℕ} {N k : ℕ}
    {E₁ : (Fin t₁ → ℕ+) → Prop} {E₂ : (Fin t₂ → ℕ+) → Prop}
    (h : HasGallaiRadoNumber k E₁ E₂) (χ : IccOne (N - 1) → Fin k)
    (hχ : Function.Surjective χ) (hno₁ : ¬ HasRainbowSol (N - 1) E₁ χ)
    (hno₂ : ¬ HasMonoSol (N - 1) E₂ χ) : N ≤ gallaiRadoNumber k E₁ E₂ := by
  have hT := isGallaiRadoThreshold_iff.mp (isGallaiRadoThreshold_gallaiRadoNumber h)
  by_contra hlt
  have hle : gallaiRadoNumber k E₁ E₂ ≤ N - 1 := by omega
  rcases hT.2.2.2 (N - 1) hle χ hχ with hr | hm
  · exact hno₁ hr
  · exact hno₂ hm

/-- Second part of Observation `\label{Obv-Gallai-Rado number}`: if `1 ≤ k`, `1 ≤ N`, `k ≤ N`, and
for all `n ≥ N` every exact `k`-coloring of `[n]` contains either a rainbow solution of `E₁` or a
monochromatic solution of `E₂`, then `HasGallaiRadoNumber k E₁ E₂` and `GR_k(E₁ : E₂) ≤ N`. -/
theorem gallaiRadoNumber_le_of_forall {t₁ t₂ : ℕ} {N k : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hkN : k ≤ N) {E₁ : (Fin t₁ → ℕ+) → Prop} {E₂ : (Fin t₂ → ℕ+) → Prop}
    (h : ∀ n : ℕ, N ≤ n → ∀ χ : IccOne n → Fin k, Function.Surjective χ →
      HasRainbowSol n E₁ χ ∨ HasMonoSol n E₂ χ) :
    HasGallaiRadoNumber k E₁ E₂ ∧ gallaiRadoNumber k E₁ E₂ ≤ N :=
  ⟨hasGallaiRadoNumber_iff.mpr ⟨N, isGallaiRadoThreshold_iff.mpr ⟨hk, hN, hkN, h⟩⟩,
    Nat.sInf_le (isGallaiRadoThreshold_iff.mpr ⟨hk, hN, hkN, h⟩)⟩

/-- Third part of Observation `\label{Obv-Gallai-Rado number}`: an exact `k`-coloring of `ℕ+`
having neither a rainbow solution of `E₁` nor a monochromatic solution of `E₂` implies
`¬ HasGallaiRadoNumber k E₁ E₂`. -/
theorem not_hasGallaiRadoNumber_of_inf {t₁ t₂ : ℕ} {k : ℕ}
    {E₁ : (Fin t₁ → ℕ+) → Prop} {E₂ : (Fin t₂ → ℕ+) → Prop}
    (χ : ℕ+ → Fin k) (hχ : Function.Surjective χ)
    (hno₁ : ¬ HasRainbowSolInf E₁ χ) (hno₂ : ¬ HasMonoSolInf E₂ χ) :
    ¬ HasGallaiRadoNumber k E₁ E₂ := by
  classical
  intro hhas
  rcases hasGallaiRadoNumber_iff.mp hhas with ⟨N, hN⟩
  rcases isGallaiRadoThreshold_iff.mp hN with ⟨_, _, _, hN2⟩
  have hex : ∀ c : Fin k, ∃ m : ℕ+, χ m = c := hχ
  choose witness hwit using hex
  let M : ℕ := max N (Finset.univ.sup (fun c : Fin k ↦ (witness c : ℕ)))
  have hNM : N ≤ M := le_max_left _ _
  have hsurj : Function.Surjective (fun z : IccOne M ↦ χ z.val) := by
    intro c
    have hwM : (witness c : ℕ) ≤ M :=
      le_trans (Finset.le_sup (f := fun d : Fin k ↦ (witness d : ℕ)) (Finset.mem_univ c))
        (le_max_right _ _)
    exact ⟨⟨witness c, hwM⟩, hwit c⟩
  rcases hN2 M hNM (fun z ↦ χ z.val) hsurj with hr | hm
  · exact hno₁ hr.to_inf
  · exact hno₂ hm.to_inf

end RainbowAndGallaiRado

end Papers.arxiv_2311_11005
