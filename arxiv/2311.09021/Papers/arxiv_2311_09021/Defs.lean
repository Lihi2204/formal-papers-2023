module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, Haonan Zhang,
   "Approximation of polynomials from Walsh tail spaces", arXiv:2311.09021,
   https://arxiv.org/abs/2311.09021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.ChaosAsymptotics
public import PaperLib.Analysis.BooleanFunction.Hypercontractivity

import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Walsh Tail Subspaces, Extended $L^r$ Norms, Hahn–Banach Tail Duality, and Moment Comparison

Foundational definitions and duality/norm API for Eskenazis–Zhang (`arXiv:2311.09021`,
*Approximation of polynomials from Walsh tail spaces*):
Walsh–Fourier band/low/tail/mid subspaces (`walshBandSubspace`, `walshLowSubspace`,
`walshTailSubspace`, `walshMidSubspace`), Plancherel orthogonality, extended $L^r$ norms
(`cubeELpNorm`) with `MeasureTheory.Lp` bridge (`cubeLpLinearEquiv`), tail distance (`tailInfDist`)
with unified Hahn–Banach duality across all $1 \le r, s \le \infty$, the dimension-free moment
comparison constant (`momentCompConst`), low-degree Fourier coefficient vectors (`fourierVec`),
elementary symmetric polynomials (`elemSymmPolyCube`), and `Fin 3 → Bool` witnesses.

## Main declarations

- `BooleanFunction.WalshTail.walshBandSubspace`, `BooleanFunction.WalshTail.walshLowSubspace`,
  `BooleanFunction.WalshTail.walshTailSubspace`, `BooleanFunction.WalshTail.walshMidSubspace`,
  `BooleanFunction.WalshTail.cubeInner_eq_zero_of_mem_walshTailSubspace_of_mem_walshLowSubspace`,
  `BooleanFunction.WalshTail.mem_walshTailSubspace_iff_forall_cubeInner_eq_zero`.
- `BooleanFunction.WalshTail.cubeELpNorm`, `BooleanFunction.WalshTail.memLp_uniformCubeMeasure`,
  `BooleanFunction.WalshTail.eLpNorm_uniformCubeMeasure_ne_top`,
  `BooleanFunction.WalshTail.cubeLpLinearEquiv`,
  `BooleanFunction.WalshTail.abs_cubeInner_le_cubeELpNorm_mul`,
  `BooleanFunction.WalshTail.exists_cubeELpNorm_dual_eq`.
- `BooleanFunction.WalshTail.tailInfDist`, `BooleanFunction.WalshTail.tailInfDist_eq_infDist_lp`,
  `BooleanFunction.WalshTail.exists_tailInfDist_eq`,
  `BooleanFunction.WalshTail.exists_walshLowSubspace_cubeInner_eq_tailInfDist`,
  `BooleanFunction.WalshTail.tailInfDist_eq_sSup_cubeInner`,
  `BooleanFunction.WalshTail.tailInfDist_one_eq_sSup_div_norm`.
- `BooleanFunction.WalshTail.momentCompConst`,
  `BooleanFunction.WalshTail.exists_momentCompConst_upper_bound`,
  `BooleanFunction.WalshTail.one_le_momentCompConst`,
  `BooleanFunction.WalshTail.HasFourierDegreeLE.cubeELpNorm_le_momentCompConst`,
  `BooleanFunction.WalshTail.momentCompConst_le_of_forall`.
- `BooleanFunction.WalshTail.degLESubsets`, `BooleanFunction.WalshTail.degLECard`,
  `BooleanFunction.WalshTail.degLEEquivFin`, `BooleanFunction.WalshTail.fourierVec`,
  `BooleanFunction.WalshTail.norm_toLp_fourierVec_eq`,
  `BooleanFunction.WalshTail.elemSymmPolyCube`,
  `BooleanFunction.WalshTail.cubeInner_elemSymmPolyCube_eq_fourierLevelProj`.

## Source correspondence

- `main.tex`: lines 130–134 (`walshBandSubspace`,
  `walshLowSubspace`, `walshTailSubspace`, `walshMidSubspace`), lines 137–140 (,
  `momentCompConst`), lines 193, 203–205 (`degLESubsets`, `degLECard`, `degLEEquivFin`,
  `fourierVec`, `elemSymmPolyCube`), line 417 (, `tailInfDist_one_eq_sSup_div_norm`,
  `tailInfDist_eq_sSup_cubeInner`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace BooleanFunction.WalshTail

open MeasureTheory
open scoped BigOperators BooleanFunction ENNReal

local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Walsh–Fourier Subspaces and Plancherel Orthogonality -/

section WalshSubspaces

/-- Spectral band subspace $\mathscr{P}_I^n$ of functions $f : (\mathrm{Fin}\,n \to \mathrm{Bool})
\to \mathbb{R}$ whose Walsh–Fourier coefficients vanish outside cardinalities in $I$. -/
def walshBandSubspace (n : ℕ) (I : Finset ℕ) : Submodule ℝ (Ω[Fin n] → ℝ) where
  carrier := {f | ∀ S : Finset (Fin n), S.card ∉ I → fourierCoeff f S = 0}
  zero_mem' S _ := fourierCoeff_zero S
  add_mem' {f g} hf hg S hS := by
    change fourierCoeff (fun x ↦ f x + g x) S = 0; rw [fourierCoeff_add, hf S hS, hg S hS, add_zero]
  smul_mem' c {f} hf S hS := by
    change fourierCoeff (fun x ↦ c * f x) S = 0; rw [fourierCoeff_smul, hf S hS, mul_zero]
lemma walshBandSubspace_def (n : ℕ) (I : Finset ℕ) :
    (walshBandSubspace n I : Set (Ω[Fin n] → ℝ)) =
      {f | ∀ S : Finset (Fin n), S.card ∉ I → fourierCoeff f S = 0} := rfl
lemma mem_walshBandSubspace_iff {n : ℕ} {I : Finset ℕ} {f : Ω[Fin n] → ℝ} :
    f ∈ walshBandSubspace n I ↔
      ∀ S : Finset (Fin n), S.card ∉ I → fourierCoeff f S = 0 := Iff.rfl
lemma walshBandSubspace_mono {n : ℕ} {I J : Finset ℕ} (hIJ : I ⊆ J) :
    walshBandSubspace n I ≤ walshBandSubspace n J := fun _ hf S hS ↦ hf S fun hSI ↦ hS (hIJ hSI)
@[simp] lemma walshChar_mem_walshBandSubspace_iff {n : ℕ} {I : Finset ℕ} (S : Finset (Fin n)) :
    walshChar S ∈ walshBandSubspace n I ↔ S.card ∈ I := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun hSI T hT ↦ ?_⟩
  · have hz := h S hnot; rw [fourierCoeff_walshChar] at hz; simp at hz
  · rw [fourierCoeff_walshChar]; simp [show S ≠ T from fun hST ↦ hT (hST ▸ hSI)]
/-- Low-degree subspace $\mathscr{P}_{\le k}^n$ of functions
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree at most $k$. -/
def walshLowSubspace (n k : ℕ) : Submodule ℝ (Ω[Fin n] → ℝ) where
  carrier := {f | HasFourierDegreeLE k f}
  zero_mem' := hasFourierDegreeLE_zero k
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c
lemma walshLowSubspace_def (n k : ℕ) :
    (walshLowSubspace n k : Set (Ω[Fin n] → ℝ)) = {f | HasFourierDegreeLE k f} := rfl
lemma mem_walshLowSubspace_iff {n k : ℕ} {f : Ω[Fin n] → ℝ} :
    f ∈ walshLowSubspace n k ↔ HasFourierDegreeLE k f := Iff.rfl
/-- Identification $\mathscr{P}_{\le k}^n = \mathscr{P}_{\{0, \dots, k\}}^n$. -/
theorem walshLowSubspace_eq_walshBandSubspace (n k : ℕ) :
    walshLowSubspace n k = walshBandSubspace n (Finset.range (k + 1)) := by
  ext f; simp only [mem_walshLowSubspace_iff, hasFourierDegreeLE_iff, mem_walshBandSubspace_iff,
    Finset.mem_range, not_lt]
  exact ⟨fun h S hS ↦ h S (Nat.lt_of_succ_le hS), fun h S hS ↦ h S (Nat.succ_le_of_lt hS)⟩
lemma walshLowSubspace_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    walshLowSubspace n k₁ ≤ walshLowSubspace n k₂ := fun _ hf ↦ hf.mono hk
lemma walshChar_mem_walshLowSubspace {n k : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ k) :
    walshChar S ∈ walshLowSubspace n k := hasFourierDegreeLE_walshChar hS
/-- Walsh tail subspace $\mathscr{P}_{> k}^n$ of functions
$g : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ whose Walsh–Fourier coefficients vanish
for all $|S| \le k$. -/
def walshTailSubspace (n k : ℕ) : Submodule ℝ (Ω[Fin n] → ℝ) where
  carrier := {g | ∀ S : Finset (Fin n), S.card ≤ k → fourierCoeff g S = 0}
  zero_mem' S _ := fourierCoeff_zero S
  add_mem' {f g} hf hg S hS := by
    change fourierCoeff (fun x ↦ f x + g x) S = 0; rw [fourierCoeff_add, hf S hS, hg S hS, add_zero]
  smul_mem' c {f} hf S hS := by
    change fourierCoeff (fun x ↦ c * f x) S = 0; rw [fourierCoeff_smul, hf S hS, mul_zero]
lemma walshTailSubspace_def (n k : ℕ) :
    (walshTailSubspace n k : Set (Ω[Fin n] → ℝ)) =
      {g | ∀ S : Finset (Fin n), S.card ≤ k → fourierCoeff g S = 0} := rfl
lemma mem_walshTailSubspace_iff {n k : ℕ} {g : Ω[Fin n] → ℝ} :
    g ∈ walshTailSubspace n k ↔
      ∀ S : Finset (Fin n), S.card ≤ k → fourierCoeff g S = 0 := Iff.rfl
/-- Identification $\mathscr{P}_{> k}^n = \mathscr{P}_{\{k + 1, \dots, n\}}^n$. -/
theorem walshTailSubspace_eq_walshBandSubspace (n k : ℕ) :
    walshTailSubspace n k = walshBandSubspace n (Finset.Icc (k + 1) n) := by
  ext g; simp only [mem_walshTailSubspace_iff, mem_walshBandSubspace_iff, Finset.mem_Icc, not_and]
  refine ⟨fun h S hS ↦ h S ?_, fun h S hS ↦ h S (fun hk1 _ ↦ absurd hS (not_le_of_gt hk1))⟩
  have hle : S.card ≤ n := by simpa using S.card_le_univ
  exact Nat.le_of_not_lt fun hk ↦ hS hk hle
lemma walshTailSubspace_antitone {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    walshTailSubspace n k₂ ≤ walshTailSubspace n k₁ := fun _ hg S hS ↦ hg S (hS.trans hk)
lemma walshChar_mem_walshTailSubspace {n k : ℕ} {S : Finset (Fin n)} (hS : k < S.card) :
    walshChar S ∈ walshTailSubspace n k := fun T hT ↦ by
  rw [fourierCoeff_walshChar]; simp [show S ≠ T from fun h ↦ not_lt_of_ge hT (h ▸ hS)]
/-- Intermediate spectral band subspace $\mathscr{P}_{> d}^n \cap \mathscr{P}_{\le k}^n$. -/
def walshMidSubspace (n d k : ℕ) : Submodule ℝ (Ω[Fin n] → ℝ) :=
  walshTailSubspace n d ⊓ walshLowSubspace n k
lemma walshMidSubspace_def (n d k : ℕ) :
    walshMidSubspace n d k = walshTailSubspace n d ⊓ walshLowSubspace n k := rfl
lemma mem_walshMidSubspace_iff {n d k : ℕ} {g : Ω[Fin n] → ℝ} :
    g ∈ walshMidSubspace n d k ↔ g ∈ walshTailSubspace n d ∧ g ∈ walshLowSubspace n k := Iff.rfl
/-- Identification $\mathscr{P}_{> d}^n \cap \mathscr{P}_{\le k}^n =
\mathscr{P}_{\{d + 1, \dots, k\}}^n$. -/
theorem walshMidSubspace_eq_walshBandSubspace (n d k : ℕ) :
    walshMidSubspace n d k = walshBandSubspace n (Finset.Icc (d + 1) k) := by
  ext g
  simp only [mem_walshMidSubspace_iff, mem_walshTailSubspace_iff, mem_walshLowSubspace_iff,
    hasFourierDegreeLE_iff, mem_walshBandSubspace_iff, Finset.mem_Icc, not_and]
  exact ⟨fun ⟨ht, hl⟩ S hS ↦ by
      by_cases hSd : S.card ≤ d
      · exact ht S hSd
      · exact hl S (Nat.lt_of_not_ge (hS (Nat.succ_le_of_lt (Nat.lt_of_not_ge hSd)))),
    fun h ↦ ⟨fun S hS ↦ h S (fun hd ↦ by omega), fun S hS ↦ h S (fun _ ↦ not_le_of_gt hS)⟩⟩

/-- Plancherel orthogonality: every element of `walshTailSubspace n k` is orthogonal under
`cubeInner` to every element of `walshLowSubspace n k`. -/
theorem cubeInner_eq_zero_of_mem_walshTailSubspace_of_mem_walshLowSubspace
    {n k : ℕ} {g h : Ω[Fin n] → ℝ} (hg : g ∈ walshTailSubspace n k)
    (hh : h ∈ walshLowSubspace n k) : cubeInner g h = 0 := by
  rw [plancherel]; refine Finset.sum_eq_zero fun S _ ↦ ?_
  by_cases hS : S.card ≤ k
  · rw [hg S hS, zero_mul]
  · rw [hh S (lt_of_not_ge hS), mul_zero]
private lemma cubeInner_sub_walshTailSubspace {n k : ℕ} {f g h : Ω[Fin n] → ℝ}
    (hg : g ∈ walshTailSubspace n k) (hh : h ∈ walshLowSubspace n k) :
    cubeInner f h = cubeInner (f - g) h := by
  change cubeInner f h = cubeInner (fun x ↦ f x - g x) h
  rw [cubeInner_sub_left, cubeInner_eq_zero_of_mem_walshTailSubspace_of_mem_walshLowSubspace hg hh,
    sub_zero]
/-- Dual characterization of the tail space: $g \in \mathscr{P}_{> k}^n$ iff $\langle g, h \rangle
= 0$ for all $h \in \mathscr{P}_{\le k}^n$. -/
theorem mem_walshTailSubspace_iff_forall_cubeInner_eq_zero {n k : ℕ} {g : Ω[Fin n] → ℝ} :
    g ∈ walshTailSubspace n k ↔ ∀ h ∈ walshLowSubspace n k, cubeInner g h = 0 :=
  ⟨fun hg _ hh ↦ cubeInner_eq_zero_of_mem_walshTailSubspace_of_mem_walshLowSubspace hg hh,
    fun h S hS ↦ by
      rw [fourierCoeff_def]; exact h (walshChar S) (walshChar_mem_walshLowSubspace hS)⟩
/-- Dual characterization of the low-degree space: $h \in \mathscr{P}_{\le k}^n$ iff
$\langle h, g \rangle = 0$ for all $g \in \mathscr{P}_{> k}^n$. -/
theorem mem_walshLowSubspace_iff_forall_cubeInner_eq_zero {n k : ℕ} {h : Ω[Fin n] → ℝ} :
    h ∈ walshLowSubspace n k ↔ ∀ g ∈ walshTailSubspace n k, cubeInner h g = 0 :=
  ⟨fun hh _ hg ↦ by
      rw [cubeInner_comm]
      exact cubeInner_eq_zero_of_mem_walshTailSubspace_of_mem_walshLowSubspace hg hh,
    fun hh S hS ↦ by
      rw [fourierCoeff_def]; exact hh (walshChar S) (walshChar_mem_walshTailSubspace hS)⟩
/-- The truncated Walsh projection $f^{\le k}$ lies in `walshLowSubspace n k`. -/
@[simp] theorem fourierTruncProj_mem_walshLowSubspace (n k : ℕ) (f : Ω[Fin n] → ℝ) :
    fourierTruncProj k f ∈ walshLowSubspace n k := hasFourierDegreeLE_fourierTruncProj k f
/-- The residual $f - f^{\le k}$ lies in `walshTailSubspace n k`. -/
@[simp] theorem sub_fourierTruncProj_mem_walshTailSubspace (n k : ℕ) (f : Ω[Fin n] → ℝ) :
    f - fourierTruncProj k f ∈ walshTailSubspace n k := fun S hS ↦ by
  change fourierCoeff (fun x ↦ f x - fourierTruncProj k f x) S = 0
  rw [fourierCoeff_sub, fourierCoeff_fourierTruncProj]; simp [hS]

end WalshSubspaces

/-! ### 2. Extended $L^r$ Norm `cubeELpNorm` and Genuine `MeasureTheory.Lp` Bridge -/

section ExtendedLpNorm

/-- Extended $L^r$ norm $\|f\|_{L^r(\mu_\iota)} :=
(\mathrm{eLpNorm}\,f\,r\,\mu_\iota).\mathrm{toReal}$ for all $r \in [0, \infty]$ on
$(\iota \to \mathrm{Bool})$. -/
def cubeELpNorm {ι : Type*} [Fintype ι] (r : ℝ≥0∞) (f : Ω[ι] → ℝ) : ℝ :=
  (MeasureTheory.eLpNorm f r (uniformCubeMeasure ι)).toReal
lemma cubeELpNorm_def {ι : Type*} [Fintype ι] (r : ℝ≥0∞) (f : Ω[ι] → ℝ) :
    cubeELpNorm r f = (MeasureTheory.eLpNorm f r (uniformCubeMeasure ι)).toReal := rfl
private lemma measurable_boolCube {κ : Type*} [Finite κ] (f : Ω[κ] → ℝ) : Measurable f :=
  Measurable.of_discrete
lemma ae_eq_uniformCubeMeasure_iff {ι : Type*} [Fintype ι] {f g : Ω[ι] → ℝ} :
    f =ᵐ[uniformCubeMeasure ι] g ↔ f = g := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ h ▸ ae_eq_rfl⟩
  by_contra hne
  have h0 : uniformCubeMeasure ι {y : Ω[ι] | f y ≠ g y} = 0 := ae_iff.mp h
  have hle : uniformCubeMeasure ι {x} ≤ uniformCubeMeasure ι {y : Ω[ι] | f y ≠ g y} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [h0, nonpos_iff_eq_zero, uniformCubeMeasure_singleton, ENNReal.inv_eq_zero] at hle
  exact (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hle

/-- Every real-valued function on $(\iota \to \mathrm{Bool})$ belongs to `MeasureTheory.MemLp`
with respect to `uniformCubeMeasure ι` for every $r \in [0, \infty]$. -/
theorem memLp_uniformCubeMeasure {ι : Type*} [Fintype ι] (r : ℝ≥0∞) (f : Ω[ι] → ℝ) :
    MeasureTheory.MemLp f r (uniformCubeMeasure ι) := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun x : Ω[ι] ↦ ‖f x‖)
  exact MeasureTheory.MemLp.of_bound (measurable_boolCube f).aestronglyMeasurable C
    (ae_of_all _ hC)
/-- Every real-valued function on $(\iota \to \mathrm{Bool})$ has finite `eLpNorm` under
`uniformCubeMeasure ι` for every $r \in [0, \infty]$. -/
theorem eLpNorm_uniformCubeMeasure_ne_top {ι : Type*} [Fintype ι] (r : ℝ≥0∞) (f : Ω[ι] → ℝ) :
    MeasureTheory.eLpNorm f r (uniformCubeMeasure ι) ≠ ⊤ :=
  (memLp_uniformCubeMeasure r f).eLpNorm_ne_top
/-- Canonical $\mathbb{R}$-linear equivalence between $(\iota \to \mathrm{Bool}) \to \mathbb{R}$
and the genuine `MeasureTheory.Lp` space `MeasureTheory.Lp ℝ r (uniformCubeMeasure ι)` for
`1 ≤ r`. -/
def cubeLpLinearEquiv (r : ℝ≥0∞) [Fact (1 ≤ r)] (ι : Type*) [Fintype ι] :
    (Ω[ι] → ℝ) ≃ₗ[ℝ] MeasureTheory.Lp ℝ r (uniformCubeMeasure ι) where
  toFun f := (memLp_uniformCubeMeasure r f).toLp f
  invFun u := ⇑u
  left_inv f := ae_eq_uniformCubeMeasure_iff.mp (MemLp.coeFn_toLp (memLp_uniformCubeMeasure r f))
  right_inv u := by
    dsimp only; rw [← sub_eq_zero, ← norm_eq_zero, Lp.toLp_coeFn u (Lp.memLp u), sub_self,
      norm_zero]
  map_add' f g := by
    apply MeasureTheory.Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_uniformCubeMeasure r (f + g)),
      Lp.coeFn_add ((memLp_uniformCubeMeasure r f).toLp f) ((memLp_uniformCubeMeasure r g).toLp g),
      MemLp.coeFn_toLp (memLp_uniformCubeMeasure r f),
      MemLp.coeFn_toLp (memLp_uniformCubeMeasure r g)] with y hy1 hy2 hy3 hy4
    rw [hy1, hy2, Pi.add_apply, Pi.add_apply, hy3, hy4]
  map_smul' c f := by
    apply MeasureTheory.Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_uniformCubeMeasure r (c • f)),
      Lp.coeFn_smul c ((memLp_uniformCubeMeasure r f).toLp f),
      MemLp.coeFn_toLp (memLp_uniformCubeMeasure r f)] with y hy1 hy2 hy3
    simpa [hy1, hy3] using hy2.symm

section LpAPI

variable {ι : Type*} [Fintype ι]

lemma cubeLpLinearEquiv_def (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : Ω[ι] → ℝ) :
    cubeLpLinearEquiv r ι f = (memLp_uniformCubeMeasure r f).toLp f := rfl
@[simp] lemma coeFn_cubeLpLinearEquiv (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : Ω[ι] → ℝ) :
    ⇑(cubeLpLinearEquiv r ι f) = f :=
  ae_eq_uniformCubeMeasure_iff.mp (MemLp.coeFn_toLp (memLp_uniformCubeMeasure r f))
@[simp] lemma cubeLpLinearEquiv_symm_apply (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (u : MeasureTheory.Lp ℝ r (uniformCubeMeasure ι)) : (cubeLpLinearEquiv r ι).symm u = ⇑u := rfl
/-- `cubeLpLinearEquiv` sends the `Lp` norm to `cubeELpNorm`. -/
@[simp] theorem norm_cubeLpLinearEquiv (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : Ω[ι] → ℝ) :
    ‖cubeLpLinearEquiv r ι f‖ = cubeELpNorm r f :=
  MeasureTheory.Lp.norm_toLp f (memLp_uniformCubeMeasure r f)
lemma dist_cubeLpLinearEquiv (r : ℝ≥0∞) [Fact (1 ≤ r)] (f g : Ω[ι] → ℝ) :
    dist (cubeLpLinearEquiv r ι f) (cubeLpLinearEquiv r ι g) = cubeELpNorm r (f - g) := by
  rw [dist_eq_norm, ← map_sub, norm_cubeLpLinearEquiv]
lemma cubeELpNorm_nonneg (r : ℝ≥0∞) (f : Ω[ι] → ℝ) : 0 ≤ cubeELpNorm r f := ENNReal.toReal_nonneg
@[simp, grind =] lemma cubeELpNorm_zero (r : ℝ≥0∞) : cubeELpNorm r (0 : Ω[ι] → ℝ) = 0 := by
  simp [cubeELpNorm_def]
lemma cubeELpNorm_eq_zero_iff {r : ℝ≥0∞} (hr : r ≠ 0) {f : Ω[ι] → ℝ} :
    cubeELpNorm r f = 0 ↔ f = 0 := by
  rw [cubeELpNorm_def, ENNReal.toReal_eq_zero_iff]
  simp only [eLpNorm_uniformCubeMeasure_ne_top r f, or_false, eLpNorm_eq_zero_iff hr]
  exact ae_eq_uniformCubeMeasure_iff
lemma cubeELpNorm_smul (r : ℝ≥0∞) (c : ℝ) (f : Ω[ι] → ℝ) :
    cubeELpNorm r (c • f) = |c| * cubeELpNorm r f := by
  have h := MeasureTheory.lpNorm_const_smul c f (uniformCubeMeasure ι) (p := r)
  simpa [cubeELpNorm_def, MeasureTheory.toReal_eLpNorm, Real.norm_eq_abs] using h
lemma cubeELpNorm_const_mul (r : ℝ≥0∞) (c : ℝ) (f : Ω[ι] → ℝ) :
    cubeELpNorm r (fun x ↦ c * f x) = |c| * cubeELpNorm r f := cubeELpNorm_smul r c f
@[simp, grind =] lemma cubeELpNorm_neg (r : ℝ≥0∞) (f : Ω[ι] → ℝ) :
    cubeELpNorm r (-f) = cubeELpNorm r f := by simp [cubeELpNorm_def]
/-- Minkowski triangle inequality for `cubeELpNorm` when $1 \le r$. -/
theorem cubeELpNorm_add_le {r : ℝ≥0∞} (hr : 1 ≤ r) (f g : Ω[ι] → ℝ) :
    cubeELpNorm r (f + g) ≤ cubeELpNorm r f + cubeELpNorm r g := by
  simpa [cubeELpNorm_def, MeasureTheory.toReal_eLpNorm] using
    MeasureTheory.lpNorm_add_le (memLp_uniformCubeMeasure r f) (g := g) hr
lemma cubeELpNorm_sub_le {r : ℝ≥0∞} (hr : 1 ≤ r) (f g : Ω[ι] → ℝ) :
    cubeELpNorm r (f - g) ≤ cubeELpNorm r f + cubeELpNorm r g := by
  simpa [sub_eq_add_neg, cubeELpNorm_neg] using cubeELpNorm_add_le hr f (-g)
lemma cubeELpNorm_sum_le {α : Type*} {r : ℝ≥0∞} (hr : 1 ≤ r) (s : Finset α)
    (f : α → Ω[ι] → ℝ) : cubeELpNorm r (fun x ↦ ∑ a ∈ s, f a x) ≤ ∑ a ∈ s, cubeELpNorm r (f a) := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (cubeELpNorm_zero r).le
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ b ∈ insert a s, f b x) = f a + fun x ↦ ∑ b ∈ s, f b x from
      funext fun x ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cubeELpNorm_add_le hr (f a) _).trans (add_le_add le_rfl ih)
lemma cubeELpNorm_const {r : ℝ≥0∞} (hr : r ≠ 0) (c : ℝ) :
    cubeELpNorm r (fun _ : Ω[ι] ↦ c) = |c| := by
  have h := MeasureTheory.lpNorm_const (α := Ω[ι]) (E := ℝ) hr
    (IsProbabilityMeasure.ne_zero (uniformCubeMeasure ι)) c
  simpa [cubeELpNorm_def, MeasureTheory.toReal_eLpNorm, Real.norm_eq_abs, Measure.real] using h
@[simp] lemma cubeELpNorm_one {r : ℝ≥0∞} (hr : r ≠ 0) : cubeELpNorm r (1 : Ω[ι] → ℝ) = 1 := by
  change cubeELpNorm r (fun _ : Ω[ι] ↦ (1 : ℝ)) = 1; rw [cubeELpNorm_const hr 1, abs_one]

/-- Monotonicity of `cubeELpNorm` in the exponent $r_1 \le r_2$. -/
theorem cubeELpNorm_mono {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) (f : Ω[ι] → ℝ) :
    cubeELpNorm r₁ f ≤ cubeELpNorm r₂ f :=
  ENNReal.toReal_mono (eLpNorm_uniformCubeMeasure_ne_top r₂ f)
    (eLpNorm_le_eLpNorm_of_exponent_le hr)

/-- Identification of `cubeELpNorm r f` with `cubeLpNorm r.toReal f` for $0 < r < \infty$. -/
theorem cubeELpNorm_eq_cubeLpNorm {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ⊤) (f : Ω[ι] → ℝ) :
    cubeELpNorm r f = cubeLpNorm r.toReal f := by
  rw [cubeELpNorm_def, MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top
      (measurable_boolCube f).aestronglyMeasurable,
    integral_uniformCubeMeasure_eq_cubeExpect, cubeLpNorm_def, one_div]
  simp_rw [Real.norm_eq_abs]
lemma cubeELpNorm_ofReal_eq_cubeLpNorm {p : ℝ} (hp : 0 < p) (f : Ω[ι] → ℝ) :
    cubeELpNorm (ENNReal.ofReal p) f = cubeLpNorm p f := by
  rw [cubeELpNorm_eq_cubeLpNorm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
/-- $L^1$ norm formula: `cubeELpNorm 1 f = cubeExpect (fun x ↦ |f x|)`. -/
theorem cubeELpNorm_one_eq (f : Ω[ι] → ℝ) : cubeELpNorm 1 f = cubeExpect (fun x ↦ |f x|) := by
  rw [cubeELpNorm_eq_cubeLpNorm one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, cubeLpNorm_one]
lemma cubeELpNorm_one_eq_cubeLpNorm (f : Ω[ι] → ℝ) : cubeELpNorm 1 f = cubeLpNorm 1 f := by
  rw [cubeELpNorm_one_eq, cubeLpNorm_one]
/-- $L^2$ norm formula: `cubeELpNorm 2 f = cubeLpNorm 2 f`. -/
theorem cubeELpNorm_two_eq (f : Ω[ι] → ℝ) : cubeELpNorm 2 f = cubeLpNorm 2 f := by
  rw [cubeELpNorm_eq_cubeLpNorm (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
lemma cubeELpNorm_two_sq (f : Ω[ι] → ℝ) :
    cubeELpNorm 2 f ^ 2 = cubeExpect (fun x ↦ f x ^ 2) := by
  rw [cubeELpNorm_two_eq, cubeLpNorm_two_sq]

/-- $L^\infty$ norm formula: `cubeELpNorm ⊤ f = ‖f‖`. -/
theorem cubeELpNorm_top_eq_norm [Fintype Ω[ι]] (f : Ω[ι] → ℝ) : cubeELpNorm ⊤ f = ‖f‖ := by
  have hm := memLp_uniformCubeMeasure (ι := ι) ⊤ f
  refine le_antisymm ?_ ?_
  · rw [cubeELpNorm_def, eLpNorm_exponent_top (measurable_boolCube f).aestronglyMeasurable]
    have hle : eLpNormEssSup f (uniformCubeMeasure ι) ≤ ‖f‖ₑ := by
      refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
      rw [← ofReal_norm (f x), ← ofReal_norm f]
      exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm f x)
    simpa only [toReal_eNorm] using ENNReal.toReal_mono eNorm_ne_top hle
  · refine (pi_norm_le_iff_of_nonneg (cubeELpNorm_nonneg ⊤ f)).mpr fun x ↦ ?_
    have hae := MeasureTheory.ae_le_lpNorm_exponent_top hm
    by_contra hnot
    have hle : uniformCubeMeasure ι {x} ≤ uniformCubeMeasure ι
        {y : Ω[ι] | ¬ ‖f y‖ ≤ MeasureTheory.lpNorm f ⊤ (uniformCubeMeasure ι)} :=
      measure_mono (Set.singleton_subset_iff.mpr hnot)
    rw [ae_iff.mp hae, nonpos_iff_eq_zero, uniformCubeMeasure_singleton, ENNReal.inv_eq_zero] at hle
    exact (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hle
/-- Unified Hölder inequality on the Boolean hypercube for all conjugate exponents
$1 \le r, s \le \infty$ with $1/r + 1/s = 1$. -/
theorem abs_cubeInner_le_cubeELpNorm_mul {r s : ℝ≥0∞}
    [r.HolderConjugate s] (f g : Ω[ι] → ℝ) :
    |cubeInner f g| ≤ cubeELpNorm r f * cubeELpNorm s g := by
  have h1 : |cubeInner f g| ≤ cubeELpNorm 1 (f * g) := by
    rw [cubeELpNorm_one_eq, cubeInner_def]; exact abs_cubeExpect_le (fun x ↦ f x * g x)
  have hhold : MeasureTheory.eLpNorm (f * g) 1 (uniformCubeMeasure ι) ≤
      MeasureTheory.eLpNorm f r (uniformCubeMeasure ι) *
        MeasureTheory.eLpNorm g s (uniformCubeMeasure ι) :=
    MeasureTheory.eLpNorm_smul_le_mul_eLpNorm (measurable_boolCube f).aestronglyMeasurable
      (measurable_boolCube g).aestronglyMeasurable
  refine h1.trans ?_
  rw [cubeELpNorm_def, cubeELpNorm_def, cubeELpNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (eLpNorm_uniformCubeMeasure_ne_top r f)
    (eLpNorm_uniformCubeMeasure_ne_top s g)) hhold
/-- Exact dual-norm attainment for `cubeELpNorm`: for any conjugate pair $1 \le r, s \le \infty$
and $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$, there exists $g$ with $\|g\|_s \le 1$ and
$\langle f, g \rangle = \|f\|_r$. -/
theorem exists_cubeELpNorm_dual_eq {r s : ℝ≥0∞}
    [r.HolderConjugate s] (f : Ω[ι] → ℝ) :
    ∃ g : Ω[ι] → ℝ, cubeELpNorm s g ≤ 1 ∧ cubeInner f g = cubeELpNorm r f := by
  have _ : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r s⟩
  have _ : Fact (1 ≤ s) := ⟨ENNReal.HolderConjugate.one_le s r⟩
  rcases r.dichotomy with rfl | hr_real
  · obtain rfl : s = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ s).1 rfl
    classical
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image (Finset.univ : Finset Ω[ι])
      (fun x ↦ |f x|) ⟨fun _ ↦ false, Finset.mem_univ _⟩
    let N : ℝ := (2 : ℝ) ^ Fintype.card ι
    have hN_pos : 0 < N := by positivity
    let g : Ω[ι] → ℝ := fun x ↦ if x = x₀ then (if 0 ≤ f x₀ then N else -N) else 0
    have hu : (@Finset.univ Ω[ι] instFintypeBoolCube) = (@Finset.univ Ω[ι] Pi.instFintype) := by
      ext x; simp [@Finset.mem_univ _ Pi.instFintype]
    refine ⟨g, ?_, ?_⟩
    · rw [cubeELpNorm_one_eq, cubeExpect_def, hu, show (@Finset.sum Ω[ι] ℝ _
        (@Finset.univ Ω[ι] Pi.instFintype) (fun x ↦ |g x|)) = N by
        rw [Finset.sum_eq_single x₀ (fun _ _ hy ↦ by simp [g, hy])
          (fun h ↦ absurd (Finset.mem_univ x₀) h)]
        simp only [g, ↓reduceIte]; split_ifs <;> simp [abs_of_pos hN_pos], div_self hN_pos.ne']
    · rw [cubeInner_def, cubeExpect_def, cubeELpNorm_top_eq_norm, hu, show (@Finset.sum Ω[ι] ℝ _
        (@Finset.univ Ω[ι] Pi.instFintype) (fun x ↦ f x * g x)) = N * |f x₀| by
        rw [Finset.sum_eq_single x₀ (fun _ _ hy ↦ by simp [g, hy])
          (fun h ↦ absurd (Finset.mem_univ x₀) h)]
        simp only [g, ↓reduceIte]; split_ifs with hfx₀ <;>
          [rw [abs_of_nonneg hfx₀]; rw [abs_of_neg (lt_of_not_ge hfx₀)]] <;> ring,
        mul_div_cancel_left₀ _ hN_pos.ne']
      exact le_antisymm (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm f x₀)
        ((pi_norm_le_iff_of_nonneg (abs_nonneg (f x₀))).mpr fun y ↦ by
          simpa only [Real.norm_eq_abs] using hx₀ y (Finset.mem_univ y))
  · rcases s.dichotomy with rfl | hs_real
    · obtain rfl : r = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ r).1 rfl
      refine ⟨fun x ↦ if 0 ≤ f x then 1 else -1, ?_, ?_⟩
      · rw [cubeELpNorm_top_eq_norm]; exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by
          rw [Real.norm_eq_abs]; split_ifs <;> norm_num
      · rw [cubeInner_def, cubeELpNorm_one_eq]; congr 1; funext x
        split_ifs with h <;> [rw [mul_one, abs_of_nonneg h];
          rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]]
    · have hr_top : r ≠ ⊤ := fun h ↦ by rw [h, ENNReal.toReal_top] at hr_real; linarith
      have hs_top : s ≠ ⊤ := fun h ↦ by rw [h, ENNReal.toReal_top] at hs_real; linarith
      have hr0 := ENNReal.HolderConjugate.ne_zero r s
      have hs0 := ENNReal.HolderConjugate.ne_zero s r
      have hpqr := ENNReal.HolderConjugate.toReal_of_ne_top hr_top hs_top
      have hp_pos := hpqr.pos; have hq_pos := hpqr.symm.pos
      by_cases hf0 : f = 0
      · subst hf0; exact ⟨0, by simp, by simp⟩
      · have hM_pos : 0 < cubeLpNorm r.toReal f := lt_of_le_of_ne (cubeLpNorm_nonneg _ _)
          (by rw [← cubeELpNorm_eq_cubeLpNorm hr0 hr_top]
              exact Ne.symm (mt (cubeELpNorm_eq_zero_iff hr0).mp hf0))
        set M : ℝ := cubeLpNorm r.toReal f
        have hpm1_mul : (r.toReal - 1) * s.toReal = r.toReal := by
          have h2 : 1 / r.toReal + 1 / s.toReal = 1 := by
            simpa only [one_div] using hpqr.inv_add_inv_eq_one
          field_simp [hp_pos.ne', hq_pos.ne'] at h2; linarith
        let g₀ : Ω[ι] → ℝ := fun x ↦ (if 0 ≤ f x then 1 else -1) * |f x| ^ (r.toReal - 1)
        let g : Ω[ι] → ℝ := fun x ↦ g₀ x / M ^ (r.toReal - 1)
        have hfg₀ : ∀ x, f x * g₀ x = |f x| ^ r.toReal := fun x ↦ by
          have hs : f x * (if 0 ≤ f x then (1 : ℝ) else -1) = |f x| := by
            split_ifs with hfx <;> [rw [mul_one, abs_of_nonneg hfx];
              rw [mul_neg_one, abs_of_neg (lt_of_not_ge hfx)]]
          rw [show f x * g₀ x = |f x| * |f x| ^ (r.toReal - 1) by dsimp [g₀]; rw [← mul_assoc, hs]]
          rcases eq_or_lt_of_le (abs_nonneg (f x)) with h0 | hpos
          · rw [← h0, zero_mul, Real.zero_rpow hp_pos.ne']
          · simpa [add_sub_cancel] using (Real.rpow_add hpos 1 (r.toReal - 1)).symm
        have habsg₀ : ∀ x, |g₀ x| ^ s.toReal = |f x| ^ r.toReal := fun x ↦ by
          have hs : |(if 0 ≤ f x then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
          simp only [g₀, abs_mul, hs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), hpm1_mul]
        have hMp_pos : 0 < M ^ (r.toReal - 1) := Real.rpow_pos_of_pos hM_pos _
        refine ⟨g, ?_, ?_⟩
        · rw [cubeELpNorm_eq_cubeLpNorm hs0 hs_top, show g = fun x ↦ (M ^ (r.toReal - 1))⁻¹ * g₀ x
            from funext fun _ ↦ by dsimp [g]; ring, cubeLpNorm_smul hq_pos,
            abs_of_pos (inv_pos.mpr hMp_pos), cubeLpNorm_def]
          simp_rw [habsg₀, ← cubeLpNorm_rpow hp_pos f]
          change (M ^ (r.toReal - 1))⁻¹ * (M ^ r.toReal) ^ (1 / s.toReal) ≤ 1
          rw [show (M ^ r.toReal) ^ (1 / s.toReal) = M ^ (r.toReal - 1) by
            conv_lhs => rw [← Real.rpow_mul hM_pos.le, ← hpm1_mul, mul_assoc,
              mul_one_div_cancel hq_pos.ne', mul_one], inv_mul_cancel₀ hMp_pos.ne']
        · rw [cubeInner_def, show (fun x ↦ f x * g x) = fun x ↦ (M ^ (r.toReal - 1))⁻¹ *
              (f x * g₀ x) from funext fun _ ↦ by dsimp [g]; ring, cubeExpect_smul]
          simp_rw [hfg₀, ← cubeLpNorm_rpow hp_pos f]; rw [cubeELpNorm_eq_cubeLpNorm hr0 hr_top]
          change (M ^ (r.toReal - 1))⁻¹ * M ^ r.toReal = M
          rw [show M ^ r.toReal = M ^ (r.toReal - 1) * M by
            rw [← Real.rpow_add_one hM_pos.ne', sub_add_cancel],
            ← mul_assoc, inv_mul_cancel₀ hMp_pos.ne', one_mul]

end LpAPI

end ExtendedLpNorm

/-! ### 3. Tail Distance and Unified Hahn–Banach Duality -/

section TailDistAndDuality

/-- Extended $L^r$ distance of $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ from the
$k$-th Walsh tail space: $\inf_{g \in \mathscr{P}_{> k}^n} \|f - g\|_r$. -/
def tailInfDist (n k : ℕ) (r : ℝ≥0∞) (f : Ω[Fin n] → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ g ∈ walshTailSubspace n k, d = cubeELpNorm r (f - g)}
lemma tailInfDist_def (n k : ℕ) (r : ℝ≥0∞) (f : Ω[Fin n] → ℝ) : tailInfDist n k r f =
    sInf {d : ℝ | ∃ g ∈ walshTailSubspace n k, d = cubeELpNorm r (f - g)} := rfl
private lemma tailInfDist_set_nonempty (n k : ℕ) (r : ℝ≥0∞) (f : Ω[Fin n] → ℝ) :
    {d : ℝ | ∃ g ∈ walshTailSubspace n k, d = cubeELpNorm r (f - g)}.Nonempty :=
  ⟨cubeELpNorm r f, 0, (walshTailSubspace n k).zero_mem, by simp⟩
private lemma tailInfDist_set_bddBelow (n k : ℕ) (r : ℝ≥0∞) (f : Ω[Fin n] → ℝ) :
    BddBelow {d : ℝ | ∃ g ∈ walshTailSubspace n k, d = cubeELpNorm r (f - g)} :=
  ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ cubeELpNorm_nonneg _ _⟩
lemma tailInfDist_nonneg (n k : ℕ) (r : ℝ≥0∞) (f : Ω[Fin n] → ℝ) : 0 ≤ tailInfDist n k r f :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ cubeELpNorm_nonneg _ _
lemma tailInfDist_le {n k : ℕ} {r : ℝ≥0∞} {f g : Ω[Fin n] → ℝ} (hg : g ∈ walshTailSubspace n k) :
    tailInfDist n k r f ≤ cubeELpNorm r (f - g) :=
  csInf_le (tailInfDist_set_bddBelow n k r f) ⟨g, hg, rfl⟩
lemma le_tailInfDist_iff {n k : ℕ} {r : ℝ≥0∞} {f : Ω[Fin n] → ℝ} {a : ℝ} :
    a ≤ tailInfDist n k r f ↔ ∀ g ∈ walshTailSubspace n k, a ≤ cubeELpNorm r (f - g) := by
  rw [tailInfDist_def, le_csInf_iff (tailInfDist_set_bddBelow n k r f)
    (tailInfDist_set_nonempty n k r f)]
  exact ⟨fun h g hg ↦ h _ ⟨g, hg, rfl⟩, fun h _ ⟨g, hg, heq⟩ ↦ heq ▸ h g hg⟩
lemma tailInfDist_sub_mem {n k : ℕ} (r : ℝ≥0∞) {f g : Ω[Fin n] → ℝ}
    (hg : g ∈ walshTailSubspace n k) : tailInfDist n k r (f - g) = tailInfDist n k r f := by
  refine le_antisymm ?_ ?_ <;> rw [le_tailInfDist_iff] <;> intro g' hg'
  · exact (tailInfDist_le ((walshTailSubspace n k).sub_mem hg' hg)).trans_eq
      (congrArg (cubeELpNorm r) (by ext x; simp only [Pi.sub_apply]; ring))
  · exact (tailInfDist_le ((walshTailSubspace n k).add_mem hg hg')).trans_eq
      (congrArg (cubeELpNorm r) (by ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring))
lemma tailInfDist_add_mem {n k : ℕ} (r : ℝ≥0∞) {f g : Ω[Fin n] → ℝ}
    (hg : g ∈ walshTailSubspace n k) : tailInfDist n k r (f + g) = tailInfDist n k r f := by
  simpa using tailInfDist_sub_mem r ((walshTailSubspace n k).neg_mem hg)
lemma tailInfDist_eq_zero_of_mem {n k : ℕ} (r : ℝ≥0∞) {f : Ω[Fin n] → ℝ}
    (hf : f ∈ walshTailSubspace n k) : tailInfDist n k r f = 0 :=
  le_antisymm ((tailInfDist_le (r := r) hf).trans_eq (by simp)) (tailInfDist_nonneg n k r f)
@[simp, grind =] lemma tailInfDist_zero (n k : ℕ) (r : ℝ≥0∞) :
    tailInfDist n k r (0 : Ω[Fin n] → ℝ) = 0 :=
  tailInfDist_eq_zero_of_mem r (walshTailSubspace n k).zero_mem
@[simp, grind =] lemma tailInfDist_neg (n k : ℕ) (r : ℝ≥0∞) (f : Ω[Fin n] → ℝ) :
    tailInfDist n k r (-f) = tailInfDist n k r f := by
  refine le_antisymm ?_ ?_ <;> rw [le_tailInfDist_iff] <;> intro g hg
  · exact (tailInfDist_le ((walshTailSubspace n k).neg_mem hg)).trans_eq (by
      rw [show -f - -g = -(f - g) by ext x; simp only [Pi.sub_apply, Pi.neg_apply]; ring,
        cubeELpNorm_neg])
  · exact (tailInfDist_le ((walshTailSubspace n k).neg_mem hg)).trans_eq (by
      rw [show f - -g = -(-f - g) by ext x; simp only [Pi.sub_apply, Pi.neg_apply]; ring,
        cubeELpNorm_neg])
lemma tailInfDist_smul (n k : ℕ) (r : ℝ≥0∞) (c : ℝ) (f : Ω[Fin n] → ℝ) :
    tailInfDist n k r (c • f) = |c| * tailInfDist n k r f := by
  by_cases hc : c = 0
  · subst hc; simp
  refine le_antisymm ?_ (le_tailInfDist_iff.mpr fun g hg ↦ ?_)
  · rw [← div_le_iff₀' (abs_pos.mpr hc), le_tailInfDist_iff]; intro g hg
    rw [div_le_iff₀' (abs_pos.mpr hc)]
    have h := tailInfDist_le (r := r) (f := c • f) ((walshTailSubspace n k).smul_mem c hg)
    rwa [← smul_sub, cubeELpNorm_smul] at h
  · have h := tailInfDist_le (r := r) (f := f) ((walshTailSubspace n k).smul_mem c⁻¹ hg)
    have hmul := mul_le_mul_of_nonneg_left h (abs_nonneg c)
    rwa [← cubeELpNorm_smul, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul] at hmul
lemma tailInfDist_add_le {n k : ℕ} {r : ℝ≥0∞} (hr : 1 ≤ r) (f₁ f₂ : Ω[Fin n] → ℝ) :
    tailInfDist n k r (f₁ + f₂) ≤ tailInfDist n k r f₁ + tailInfDist n k r f₂ := by
  have h1 : ∀ g₁ ∈ walshTailSubspace n k, ∀ g₂ ∈ walshTailSubspace n k,
      tailInfDist n k r (f₁ + f₂) ≤ cubeELpNorm r (f₁ - g₁) + cubeELpNorm r (f₂ - g₂) :=
    fun g₁ hg₁ g₂ hg₂ ↦ (tailInfDist_le ((walshTailSubspace n k).add_mem hg₁ hg₂)).trans (by
      rw [show f₁ + f₂ - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) by abel]
      exact cubeELpNorm_add_le hr _ _)
  rw [← sub_le_iff_le_add, le_tailInfDist_iff]
  exact fun g₁ hg₁ ↦ sub_le_comm.mp (le_tailInfDist_iff.mpr fun g₂ hg₂ ↦
    sub_le_iff_le_add'.mpr (h1 g₁ hg₁ g₂ hg₂))
lemma tailInfDist_le_cubeELpNorm (n k : ℕ) (r : ℝ≥0∞) (f : Ω[Fin n] → ℝ) :
    tailInfDist n k r f ≤ cubeELpNorm r f := by
  simpa using tailInfDist_le (r := r) (f := f) (walshTailSubspace n k).zero_mem
/-- Monotonicity of `tailInfDist` in the exponent $r_1 \le r_2$. -/
theorem tailInfDist_mono {n k : ℕ} {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) (f : Ω[Fin n] → ℝ) :
    tailInfDist n k r₁ f ≤ tailInfDist n k r₂ f :=
  le_tailInfDist_iff.mpr fun _ hg ↦ (tailInfDist_le hg).trans (cubeELpNorm_mono hr _)
lemma tailInfDist_mono_cutoff {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : ℝ≥0∞) (f : Ω[Fin n] → ℝ) :
    tailInfDist n k₁ r f ≤ tailInfDist n k₂ r f :=
  le_tailInfDist_iff.mpr fun _ hg ↦ tailInfDist_le (walshTailSubspace_antitone hk hg)
/-- Identification of `tailInfDist n k r f` with `Metric.infDist` in `MeasureTheory.Lp ℝ r`. -/
theorem tailInfDist_eq_infDist_lp (n k : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : Ω[Fin n] → ℝ) :
    tailInfDist n k r f = Metric.infDist (cubeLpLinearEquiv r (Fin n) f)
      ((walshTailSubspace n k).map (cubeLpLinearEquiv r (Fin n)).toLinearMap :
        Set (MeasureTheory.Lp ℝ r (uniformCubeMeasure (Fin n)))) := by
  let S : Submodule ℝ (MeasureTheory.Lp ℝ r (uniformCubeMeasure (Fin n))) :=
    (walshTailSubspace n k).map (cubeLpLinearEquiv r (Fin n)).toLinearMap
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infDist ⟨0, S.zero_mem⟩]; rintro y ⟨g, hg, rfl⟩
    change tailInfDist n k r f ≤
      dist (cubeLpLinearEquiv r (Fin n) f) (cubeLpLinearEquiv r (Fin n) g)
    rw [dist_cubeLpLinearEquiv]; exact tailInfDist_le hg
  · rw [le_tailInfDist_iff]; intro g hg
    rw [← dist_cubeLpLinearEquiv]; exact Metric.infDist_le_dist_of_mem ⟨g, hg, rfl⟩
/-- Attainment of `tailInfDist n k r f` by some $g \in \mathscr{P}_{> k}^n$ for all $1 \le r$. -/
theorem exists_tailInfDist_eq (n k : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : Ω[Fin n] → ℝ) :
    ∃ g ∈ walshTailSubspace n k, cubeELpNorm r (f - g) = tailInfDist n k r f := by
  let E := MeasureTheory.Lp ℝ r (uniformCubeMeasure (Fin n))
  let S : Submodule ℝ E := (walshTailSubspace n k).map (cubeLpLinearEquiv r (Fin n)).toLinearMap
  have _ : FiniteDimensional ℝ E := (cubeLpLinearEquiv r (Fin n)).finiteDimensional
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨_, ⟨g, hg, rfl⟩, hyd⟩ :=
    (Submodule.isClosed_of_finiteDimensional S).exists_infDist_eq_dist
    ⟨0, S.zero_mem⟩ (cubeLpLinearEquiv r (Fin n) f)
  refine ⟨g, hg, ?_⟩
  change Metric.infDist (cubeLpLinearEquiv r (Fin n) f) (S : Set E) =
    dist (cubeLpLinearEquiv r (Fin n) f) (cubeLpLinearEquiv r (Fin n) g) at hyd
  rw [← dist_cubeLpLinearEquiv, ← hyd, tailInfDist_eq_infDist_lp]

/-- **Unified Hahn–Banach Tail-Distance Attainment**: for all $n, k \in \mathbb{N}$, all
conjugate exponents $1 \le r, s \le \infty$ with $1/r + 1/s = 1$, and all $f$, there exists
$h \in \mathscr{P}_{\le k}^n$ with $\|h\|_r \le 1$ and $\langle f, h \rangle =
\inf_{g \in \mathscr{P}_{> k}^n} \|f - g\|_s$. -/
theorem exists_walshLowSubspace_cubeInner_eq_tailInfDist (n k : ℕ) {r s : ℝ≥0∞}
    [r.HolderConjugate s] (f : Ω[Fin n] → ℝ) :
    ∃ h ∈ walshLowSubspace n k, cubeELpNorm r h ≤ 1 ∧ cubeInner f h = tailInfDist n k s f := by
  have _ : Fact (1 ≤ s) := ⟨ENNReal.HolderConjugate.one_le s r⟩
  let E := MeasureTheory.Lp ℝ s (uniformCubeMeasure (Fin n))
  let e := cubeLpLinearEquiv s (Fin n)
  let S : Submodule ℝ E := (walshTailSubspace n k).map e.toLinearMap
  obtain ⟨φ, hφ_ann, hφ_norm, hφ_eq⟩ := S.exists_dual_eq_infDist (e f)
  let h : Ω[Fin n] → ℝ := fun x ↦ ∑ T : Finset (Fin n), φ (e (walshChar T)) * walshChar T x
  have hcoeff : ∀ T : Finset (Fin n), fourierCoeff h T = φ (e (walshChar T)) := fun T ↦ by
    classical
    change fourierCoeff (fun x ↦ ∑ U : Finset (Fin n), φ (e (walshChar U)) * walshChar U x) T = _
    rw [fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
    rw [Finset.sum_eq_single T (fun _ _ hUT ↦ by simp [hUT])
      (fun hT ↦ absurd (Finset.mem_univ T) hT)]; simp
  have hpair : ∀ u : Ω[Fin n] → ℝ, cubeInner u h = φ (e u) := fun u ↦ by
    have hu_exp : u = ∑ T : Finset (Fin n), fourierCoeff u T • walshChar T := by
      ext x; rw [fourier_inversion u x]; simp [Finset.sum_apply]
    calc cubeInner u h
        = ∑ T : Finset (Fin n), fourierCoeff u T * fourierCoeff h T := plancherel u h
      _ = ∑ T : Finset (Fin n), fourierCoeff u T * φ (e (walshChar T)) := by simp_rw [hcoeff]
      _ = φ (e (∑ T : Finset (Fin n), fourierCoeff u T • walshChar T)) := by
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = φ (e u) := by rw [← hu_exp]
  refine ⟨h, fun T hT ↦ ?_, ?_, ?_⟩
  · rw [hcoeff T]
    exact hφ_ann (e (walshChar T)) ⟨walshChar T, walshChar_mem_walshTailSubspace hT, rfl⟩
  · obtain ⟨u, hu_norm, hu_eq⟩ := exists_cubeELpNorm_dual_eq (r := r) (s := s) h
    rw [← hu_eq, cubeInner_comm, hpair u]
    calc φ (e u) ≤ ‖φ (e u)‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖e u‖ := φ.le_opNorm (e u)
      _ ≤ 1 * cubeELpNorm s u := by
          rw [norm_cubeLpLinearEquiv]
          exact mul_le_mul hφ_norm le_rfl (cubeELpNorm_nonneg s u) zero_le_one
      _ ≤ 1 := by linarith
  · rw [hpair f]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, tailInfDist_eq_infDist_lp] using hφ_eq

/-- **Unified Hahn–Banach Dual Supremum Formula**: for all $n, k \in \mathbb{N}$ and conjugate
exponents $1 \le r, s \le \infty$,
$\inf_{g \in \mathscr{P}_{> k}^n} \|f - g\|_s = \sup \{ |\langle f, h \rangle| :
h \in \mathscr{P}_{\le k}^n, \|h\|_r \le 1 \}$. -/
theorem tailInfDist_eq_sSup_cubeInner (n k : ℕ) {r s : ℝ≥0∞}
    [r.HolderConjugate s] (f : Ω[Fin n] → ℝ) :
    tailInfDist n k s f =
      sSup {v : ℝ | ∃ h ∈ walshLowSubspace n k, cubeELpNorm r h ≤ 1 ∧ v = |cubeInner f h|} := by
  let T : Set ℝ :=
    {v : ℝ | ∃ h ∈ walshLowSubspace n k, cubeELpNorm r h ≤ 1 ∧ v = |cubeInner f h|}
  have hT_ne : T.Nonempty := ⟨0, 0, (walshLowSubspace n k).zero_mem, by simp, by simp⟩
  have hT_ub : ∀ v ∈ T, v ≤ tailInfDist n k s f := by
    rintro v ⟨h, hh, hh_norm, rfl⟩
    rw [le_tailInfDist_iff]; intro g hg
    rw [cubeInner_sub_walshTailSubspace hg hh]
    exact (abs_cubeInner_le_cubeELpNorm_mul (f - g) h).trans
      ((mul_le_mul_of_nonneg_left hh_norm (cubeELpNorm_nonneg _ _)).trans_eq (mul_one _))
  refine le_antisymm ?_ (csSup_le hT_ne hT_ub)
  obtain ⟨h, hh, hh_norm, hh_eq⟩ :=
    exists_walshLowSubspace_cubeInner_eq_tailInfDist n k (r := r) (s := s) f
  exact le_csSup ⟨tailInfDist n k s f, hT_ub⟩
    ⟨h, hh, hh_norm, by rw [hh_eq, abs_of_nonneg (tailInfDist_nonneg n k s f)]⟩

/-- Upper bound helper for $L^1$ tail-distance duality: for any nonzero
$h \in \mathscr{P}_{\le k}^n$, $|\langle f, h \rangle| / \|h\|_\infty \le
\inf_{g \in \mathscr{P}_{> k}^n} \|f - g\|_1$. -/
theorem abs_cubeInner_div_norm_le_tailInfDist {n k : ℕ} {f h : Ω[Fin n] → ℝ}
    (hh : h ∈ walshLowSubspace n k) (hh0 : h ≠ 0) :
    |cubeInner f h| / ‖h‖ ≤ tailInfDist n k 1 f := by
  rw [le_tailInfDist_iff]; intro g hg
  rw [div_le_iff₀ (norm_pos_iff.mpr hh0), cubeInner_sub_walshTailSubspace hg hh,
    ← cubeELpNorm_top_eq_norm h]
  exact abs_cubeInner_le_cubeELpNorm_mul (r := 1) (s := ⊤) (f - g) h

lemma cubeInner_div_norm_le_tailInfDist {n k : ℕ} {f h : Ω[Fin n] → ℝ}
    (hh : h ∈ walshLowSubspace n k) (hh0 : h ≠ 0) :
    cubeInner f h / ‖h‖ ≤ tailInfDist n k 1 f :=
  (div_le_div_of_nonneg_right (le_abs_self _) (norm_nonneg h)).trans
    (abs_cubeInner_div_norm_le_tailInfDist hh hh0)

/-- **Endpoint $L^1$–$L^\infty$ Hahn–Banach Duality (`eq:hb`)**:
$\inf_{g \in \mathscr{P}_{> k}^n} \|f - g\|_1 =
\sup_{0 \ne h \in \mathscr{P}_{\le k}^n} \frac{\langle f, h \rangle}{\|h\|_\infty}$. -/
theorem tailInfDist_one_eq_sSup_div_norm (n k : ℕ) (f : Ω[Fin n] → ℝ) :
    tailInfDist n k 1 f =
      sSup {v : ℝ | ∃ h ∈ walshLowSubspace n k, h ≠ 0 ∧ v = cubeInner f h / ‖h‖} := by
  let S : Set ℝ := {v : ℝ | ∃ h ∈ walshLowSubspace n k, h ≠ 0 ∧ v = cubeInner f h / ‖h‖}
  have h1_mem : (1 : Ω[Fin n] → ℝ) ∈ walshLowSubspace n k := hasFourierDegreeLE_const k 1
  have h1_ne : (1 : Ω[Fin n] → ℝ) ≠ 0 := fun h ↦ by
    have hv := congrFun h (fun _ ↦ false); simp at hv
  have hS_ne : S.Nonempty := ⟨cubeInner f 1 / ‖(1 : Ω[Fin n] → ℝ)‖, 1, h1_mem, h1_ne, rfl⟩
  have hS_ub : ∀ v ∈ S, v ≤ tailInfDist n k 1 f := fun _ ⟨h, hh, hh0, hv⟩ ↦ hv ▸
    cubeInner_div_norm_le_tailInfDist hh hh0
  have hS_bdd : BddAbove S := ⟨tailInfDist n k 1 f, hS_ub⟩
  refine le_antisymm ?_ (csSup_le hS_ne hS_ub)
  rcases (tailInfDist_nonneg n k 1 f).eq_or_lt with h0 | hpos
  · rw [← h0]
    by_cases hnonneg : 0 ≤ cubeInner f 1
    · exact (div_nonneg hnonneg (norm_nonneg _)).trans (le_csSup hS_bdd ⟨1, h1_mem, h1_ne, rfl⟩)
    · have hneg : 0 ≤ cubeInner f (-1) := by
        change 0 ≤ cubeInner f (fun x ↦ -(1 : Ω[Fin n] → ℝ) x)
        rw [show (fun x ↦ -(1 : Ω[Fin n] → ℝ) x) = fun x ↦ (-1 : ℝ) * (1 : Ω[Fin n] → ℝ) x by
          funext x; ring, cubeInner_smul_right]
        linarith [lt_of_not_ge hnonneg]
      exact (div_nonneg hneg (norm_nonneg _)).trans
        (le_csSup hS_bdd ⟨-1, (walshLowSubspace n k).neg_mem h1_mem, neg_ne_zero.mpr h1_ne, rfl⟩)
  · obtain ⟨h, hh, hh_norm, hh_eq⟩ :=
      exists_walshLowSubspace_cubeInner_eq_tailInfDist n k (r := ⊤) (s := 1) f
    have hh0 : h ≠ 0 := fun hz ↦ by rw [hz, cubeInner_zero_right] at hh_eq; linarith
    have hnorm_le : ‖h‖ ≤ 1 := by rwa [← cubeELpNorm_top_eq_norm]
    have hle_div : tailInfDist n k 1 f ≤ cubeInner f h / ‖h‖ := by
      rw [← hh_eq, le_div_iff₀ (norm_pos_iff.mpr hh0)]
      exact mul_le_of_le_one_right (hh_eq.symm ▸ hpos.le) hnorm_le
    exact hle_div.trans (le_csSup hS_bdd ⟨h, hh, hh0, rfl⟩)
end TailDistAndDuality
/-! ### 4. Moment Comparison Constant `momentCompConst` -/
section MomentComparison

/-- Dimension-free optimal moment comparison constant $\mathsf{M}_{p, q}(k)$ for degree-$\le k$
Walsh polynomials (`eq:mom` in `main.tex:137–140`). -/
def momentCompConst (p q : ℝ≥0∞) (k : ℕ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ {n : ℕ}, k ≤ n → ∀ f : Ω[Fin n] → ℝ,
    HasFourierDegreeLE k f → cubeELpNorm q f ≤ C * cubeELpNorm p f}
lemma momentCompConst_def (p q : ℝ≥0∞) (k : ℕ) :
    momentCompConst p q k = sInf {C : ℝ | 0 ≤ C ∧ ∀ {n : ℕ}, k ≤ n → ∀ f : Ω[Fin n] → ℝ,
      HasFourierDegreeLE k f → cubeELpNorm q f ≤ C * cubeELpNorm p f} := rfl
lemma momentCompConst_nonneg (p q : ℝ≥0∞) (k : ℕ) : 0 ≤ momentCompConst p q k :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- Hypercontractive existence of a finite dimension-free moment comparison constant for all
$1 \le p \le q < \infty$. -/
theorem exists_momentCompConst_upper_bound {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, k ≤ n → ∀ f : Ω[Fin n] → ℝ,
      HasFourierDegreeLE k f → cubeELpNorm q f ≤ C * cubeELpNorm p f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
  have hp_top : p ≠ ⊤ := (hpq.trans_lt hq.lt_top).ne
  have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  let C₂ : ℝ := max 1 ((q.toReal - 1) ^ ((k : ℝ) / 2))
  have hC₂_nn : 0 ≤ C₂ := le_max_of_le_left zero_le_one
  have hq_bound : ∀ {n : ℕ} (f : Ω[Fin n] → ℝ), HasFourierDegreeLE k f →
      cubeELpNorm q f ≤ C₂ * cubeELpNorm 2 f := fun f hf ↦ by
    rcases le_or_gt q.toReal 2 with hq2 | hq2
    · exact (cubeELpNorm_mono (by
        simpa [ENNReal.ofReal_toReal hq] using ENNReal.ofReal_le_ofReal hq2) f).trans
        (le_mul_of_one_le_left (cubeELpNorm_nonneg _ _) (le_max_left _ _))
    · rw [cubeELpNorm_eq_cubeLpNorm hq0 hq, cubeELpNorm_two_eq]
      exact (hf.cubeLpNorm_le_two hq2.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (cubeLpNorm_nonneg _ _))
  have h2_bound : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {n : ℕ} (f : Ω[Fin n] → ℝ), HasFourierDegreeLE k f →
      cubeELpNorm 2 f ≤ C₁ * cubeELpNorm p f := by
    rcases le_or_gt 2 p.toReal with hp2 | hp2
    · exact ⟨1, zero_le_one, fun f _ ↦ by
        simpa only [one_mul] using cubeELpNorm_mono (by
          simpa [ENNReal.ofReal_toReal hp_top] using ENNReal.ofReal_le_ofReal hp2) f⟩
    · rcases eq_or_lt_of_le hp_real with hp1 | hp1
      · refine ⟨(3 : ℝ) ^ k, by positivity, fun f hf ↦ ?_⟩
        rw [cubeELpNorm_two_eq, cubeELpNorm_eq_cubeLpNorm hp0 hp_top, ← hp1]
        exact hf.cubeLpNorm_two_le_one
      · refine ⟨(p.toReal - 1) ^ (-((k : ℝ) / 2)), Real.rpow_nonneg (by linarith) _, fun f hf ↦ ?_⟩
        rw [cubeELpNorm_two_eq, cubeELpNorm_eq_cubeLpNorm hp0 hp_top]
        exact hf.cubeLpNorm_two_le hp1 hp2.le
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := h2_bound
  exact ⟨C₂ * C₁, mul_nonneg hC₂_nn hC₁_nn, fun _ f hf ↦
    (hq_bound f hf).trans ((mul_le_mul_of_nonneg_left (hC₁ f hf) hC₂_nn).trans_eq (by ring))⟩

/-- Lower bound $1 \le \mathsf{M}_{p, q}(k)$ tested on $f \equiv 1$ at $n = k$. -/
theorem one_le_momentCompConst {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤) (k : ℕ) :
    1 ≤ momentCompConst p q k := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_momentCompConst_upper_bound hp hpq hq k
  rw [momentCompConst_def]
  refine le_csInf ⟨C₀, hC₀_nn, hC₀⟩ fun C ⟨_, hC⟩ ↦ ?_
  have h1 := hC (n := k) le_rfl (1 : Ω[Fin k] → ℝ) (hasFourierDegreeLE_const k 1)
  rwa [cubeELpNorm_one (zero_lt_one.trans_le (hp.trans hpq)).ne',
    cubeELpNorm_one (zero_lt_one.trans_le hp).ne', mul_one] at h1

/-- Moment comparison inequality $\|f\|_q \le \mathsf{M}_{p, q}(k)\,\|f\|_p$ for every
$n \ge k$ and every $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ of degree at most
$k$, for $1 \le p \le q < \infty$. -/
theorem HasFourierDegreeLE.cubeELpNorm_le_momentCompConst {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) (hq : q ≠ ⊤) {k n : ℕ} (hn : k ≤ n) {f : Ω[Fin n] → ℝ}
    (hf : HasFourierDegreeLE k f) :
    cubeELpNorm q f ≤ momentCompConst p q k * cubeELpNorm p f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hf0 : cubeELpNorm p f = 0
  · obtain rfl : f = 0 := (cubeELpNorm_eq_zero_iff hp0).mp hf0; simp
  · have hpos : 0 < cubeELpNorm p f := lt_of_le_of_ne (cubeELpNorm_nonneg _ _) (Ne.symm hf0)
    rw [← div_le_iff₀ hpos, momentCompConst_def]
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_momentCompConst_upper_bound hp hpq hq k
    exact le_csInf ⟨C₀, hC₀_nn, hC₀⟩ fun C ⟨_, hC⟩ ↦ (div_le_iff₀ hpos).mpr (hC hn f hf)

/-- Upper bound characterization for `momentCompConst`. -/
theorem momentCompConst_le_of_forall {p q : ℝ≥0∞} {k : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ {n : ℕ}, k ≤ n → ∀ f : Ω[Fin n] → ℝ,
      HasFourierDegreeLE k f → cubeELpNorm q f ≤ C * cubeELpNorm p f) :
    momentCompConst p q k ≤ C := csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC0, hC⟩

/-- Diagonal identity $\mathsf{M}_{p, p}(k) = 1$ for $1 \le p < \infty$. -/
@[simp] theorem momentCompConst_self {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (k : ℕ) :
    momentCompConst p p k = 1 :=
  le_antisymm (momentCompConst_le_of_forall zero_le_one fun _ _ _ ↦ by rw [one_mul])
    (one_le_momentCompConst hp le_rfl hp_top k)

/-- Degree-$0$ identity $\mathsf{M}_{p, q}(0) = 1$ for $1 \le p \le q < \infty$. -/
@[simp] theorem momentCompConst_zero {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤) :
    momentCompConst p q 0 = 1 := by
  refine le_antisymm (momentCompConst_le_of_forall zero_le_one fun {n} _ f hf ↦ ?_)
    (one_le_momentCompConst hp hpq hq 0)
  have hconst : f = fun _ ↦ cubeExpect f := by
    ext x; rw [eq_fourierTruncProj_of_hasFourierDegreeLE hf x, fourierTruncProj_def]
    have hsub : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ 0) = {∅} := by
      ext S; simp [Finset.card_eq_zero]
    rw [hsub, Finset.sum_singleton, walshChar_empty, mul_one, fourierCoeff_empty]
  rw [hconst, cubeELpNorm_const (zero_lt_one.trans_le (hp.trans hpq)).ne',
    cubeELpNorm_const (zero_lt_one.trans_le hp).ne', one_mul]

end MomentComparison

/-! ### 5. Fourier Coefficient Vectors and Elementary Symmetric Polynomials -/

section FourierVecAndElemSymm

/-- The `Finset` of all subsets $S \subseteq \mathrm{Fin}\,n$ with $|S| \le d$. -/
def degLESubsets (n d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S ↦ S.card ≤ d)
lemma degLESubsets_def (n d : ℕ) :
    degLESubsets n d = Finset.univ.filter (fun S ↦ S.card ≤ d) := rfl
@[simp, grind =] lemma mem_degLESubsets_iff {n d : ℕ} {S : Finset (Fin n)} :
    S ∈ degLESubsets n d ↔ S.card ≤ d := by simp [degLESubsets_def]
lemma degLESubsets_nonempty (n d : ℕ) : (degLESubsets n d).Nonempty :=
  ⟨∅, mem_degLESubsets_iff.mpr (Nat.zero_le d)⟩
/-- Cardinality $m = \binom{n}{0} + \dots + \binom{n}{d}$ of `{S : Finset (Fin n) | S.card ≤ d}`. -/
def degLECard (n d : ℕ) : ℕ := (degLESubsets n d).card
lemma degLECard_def (n d : ℕ) : degLECard n d = (degLESubsets n d).card := rfl
lemma degLECard_pos (n d : ℕ) : 0 < degLECard n d := Finset.card_pos.mpr (degLESubsets_nonempty n d)
/-- Exact binomial sum formula $\mathrm{degLECard}(n, d) = \sum_{j = 0}^d \binom{n}{j}$. -/
theorem degLECard_eq_sum (n d : ℕ) :
    degLECard n d = ∑ j ∈ Finset.range (d + 1), n.choose j := by
  rw [degLECard_def, Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (t := Finset.range (d + 1)) (fun S hS ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_degLESubsets_iff.mp hS)))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfilt : (degLESubsets n d).filter (fun S ↦ S.card = j) =
      (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext S; simp only [Finset.mem_filter, mem_degLESubsets_iff, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hjd, h⟩⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
/-- Canonical bijection `{S : Finset (Fin n) // S.card ≤ d} ≃ Fin (degLECard n d)`. -/
def degLEEquivFin (n d : ℕ) : {S : Finset (Fin n) // S.card ≤ d} ≃ Fin (degLECard n d) :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_degLESubsets_iff.symm).trans (degLESubsets n d).equivFin
lemma degLEEquivFin_symm_mem (n d : ℕ) (i : Fin (degLECard n d)) :
    ((degLEEquivFin n d).symm i).1 ∈ degLESubsets n d :=
  mem_degLESubsets_iff.mpr ((degLEEquivFin n d).symm i).2
/-- Summing over `Fin (degLECard n d)` matches summing over `degLESubsets n d`. -/
theorem sum_degLECard_eq_sum_degLESubsets {M : Type*} [AddCommMonoid M]
    (n d : ℕ) (φ : Finset (Fin n) → M) :
    (∑ i : Fin (degLECard n d), φ ((degLEEquivFin n d).symm i).1) =
      ∑ S ∈ degLESubsets n d, φ S := by
  rw [Fintype.sum_equiv (degLEEquivFin n d).symm
    (fun i : Fin (degLECard n d) ↦ φ ((degLEEquivFin n d).symm i).1)
    (fun S : {S : Finset (Fin n) // S.card ≤ d} ↦ φ S.1) (fun _ ↦ rfl),
    ← Finset.sum_coe_sort (degLESubsets n d)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ mem_degLESubsets_iff.symm)
    _ (fun S ↦ φ S.1) (fun _ ↦ rfl)
/-- Vector of low-degree Walsh–Fourier coefficients $(\widehat{f}(S))_{|S| \le d}$ in
$\mathbb{R}^{\mathrm{degLECard}(n, d)}$. -/
def fourierVec (n d : ℕ) (f : Ω[Fin n] → ℝ) : Fin (degLECard n d) → ℝ :=
  fun i ↦ fourierCoeff f ((degLEEquivFin n d).symm i).1
lemma fourierVec_def (n d : ℕ) (f : Ω[Fin n] → ℝ) :
    fourierVec n d f = fun i ↦ fourierCoeff f ((degLEEquivFin n d).symm i).1 := rfl
@[simp, grind =] lemma fourierVec_apply (n d : ℕ) (f : Ω[Fin n] → ℝ) (i : Fin (degLECard n d)) :
    fourierVec n d f i = fourierCoeff f ((degLEEquivFin n d).symm i).1 := rfl
lemma fourierVec_apply_degLEEquivFin (n d : ℕ) (f : Ω[Fin n] → ℝ)
    (S : {S : Finset (Fin n) // S.card ≤ d}) :
    fourierVec n d f (degLEEquivFin n d S) = fourierCoeff f S.1 := by simp
@[simp, grind =] lemma fourierVec_zero (n d : ℕ) : fourierVec n d 0 = 0 := by ext i; simp
@[simp, grind =] lemma fourierVec_neg (n d : ℕ) (f : Ω[Fin n] → ℝ) :
    fourierVec n d (-f) = -fourierVec n d f := by
  ext i; change fourierCoeff (fun x ↦ -f x) _ = -fourierCoeff f _; rw [fourierCoeff_neg]
lemma fourierVec_add (n d : ℕ) (f g : Ω[Fin n] → ℝ) :
    fourierVec n d (f + g) = fourierVec n d f + fourierVec n d g := by
  ext i; exact fourierCoeff_add f g _
lemma fourierVec_sub (n d : ℕ) (f g : Ω[Fin n] → ℝ) :
    fourierVec n d (f - g) = fourierVec n d f - fourierVec n d g := by
  ext i; exact fourierCoeff_sub f g _
lemma fourierVec_smul (n d : ℕ) (c : ℝ) (f : Ω[Fin n] → ℝ) :
    fourierVec n d (c • f) = c • fourierVec n d f := by
  ext i; exact fourierCoeff_smul c f _
lemma fourierVec_fourierTruncProj (n d : ℕ) (f : Ω[Fin n] → ℝ) :
    fourierVec n d (fourierTruncProj d f) = fourierVec n d f := by
  ext i; rw [fourierVec_apply, fourierVec_apply, fourierCoeff_fourierTruncProj]
  split_ifs with h
  · rfl
  · exact absurd ((degLEEquivFin n d).symm i).2 h
lemma dotProduct_fourierVec (n d : ℕ) (f g : Ω[Fin n] → ℝ) :
    dotProduct (fourierVec n d f) (fourierVec n d g) =
      ∑ S ∈ degLESubsets n d, fourierCoeff f S * fourierCoeff g S := by
  change (∑ i : Fin (degLECard n d), fourierVec n d f i * fourierVec n d g i) = _
  simp_rw [fourierVec_apply]
  exact sum_degLECard_eq_sum_degLESubsets n d (fun S ↦ fourierCoeff f S * fourierCoeff g S)
lemma dotProduct_fourierVec_eq_cubeInner {n d : ℕ} {f g : Ω[Fin n] → ℝ}
    (hf : HasFourierDegreeLE d f) :
    dotProduct (fourierVec n d f) (fourierVec n d g) = cubeInner f g := by
  rw [dotProduct_fourierVec, plancherel, degLESubsets_def]
  refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun S _ hnot ↦ ?_
  rw [hf S (lt_of_not_ge fun hle ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle⟩)), zero_mul]
/-- Exact $\ell^p$ norm formula for `WithLp.toLp p (fourierVec n d f)` for $0 < p < \infty$. -/
theorem norm_toLp_fourierVec_eq {p : ℝ≥0∞} (hp : 0 < p.toReal) (n d : ℕ) (f : Ω[Fin n] → ℝ) :
    ‖WithLp.toLp p (fourierVec n d f)‖ =
      (∑ S ∈ degLESubsets n d, |fourierCoeff f S| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum hp]; congr 1
  simp only [Real.norm_eq_abs, fourierVec_apply]
  exact sum_degLECard_eq_sum_degLESubsets n d (fun S ↦ |fourierCoeff f S| ^ p.toReal)
/-- Exact $\ell^\infty$ norm formula for `WithLp.toLp ⊤ (fourierVec n d f)`. -/
theorem norm_toLp_top_fourierVec_eq (n d : ℕ) (f : Ω[Fin n] → ℝ) :
    ‖WithLp.toLp ⊤ (fourierVec n d f)‖ =
      (degLESubsets n d).sup' (degLESubsets_nonempty n d) (fun S ↦ |fourierCoeff f S|) := by
  have _ : Nonempty (Fin (degLECard n d)) := Fin.pos_iff_nonempty.mp (degLECard_pos n d)
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finset.sup'_le _ _ fun S hS ↦ ?_)
  · rw [PiLp.toLp_apply, Real.norm_eq_abs, fourierVec_apply]
    exact Finset.le_sup' (fun T ↦ |fourierCoeff f T|) (degLEEquivFin_symm_mem n d i)
  · have hle := le_ciSup (Finite.bddAbove_range fun i ↦ ‖WithLp.toLp ⊤ (fourierVec n d f) i‖)
      (degLEEquivFin n d ⟨S, mem_degLESubsets_iff.mp hS⟩)
    simpa only [PiLp.toLp_apply, Real.norm_eq_abs, fourierVec_apply_degLEEquivFin] using hle
lemma norm_toLp_top_fourierVec_le_iff {n d : ℕ} {f : Ω[Fin n] → ℝ} {C : ℝ} :
    ‖WithLp.toLp ⊤ (fourierVec n d f)‖ ≤ C ↔ ∀ S ∈ degLESubsets n d, |fourierCoeff f S| ≤ C := by
  rw [norm_toLp_top_fourierVec_eq]
  exact ⟨fun h S hS ↦ (Finset.le_sup' (fun T ↦ |fourierCoeff f T|) hS).trans h, Finset.sup'_le _ _⟩

/-- Degree-$l$ elementary symmetric multilinear polynomial $f_l(x) := \sum_{|S| = l} \chi_S(x)$
on $(\mathrm{Fin}\,n \to \mathrm{Bool})$ (`main.tex:204`). -/
def elemSymmPolyCube (n l : ℕ) : Ω[Fin n] → ℝ := elemSymmRaw n l
lemma elemSymmPolyCube_def (n l : ℕ) : elemSymmPolyCube n l = elemSymmRaw n l := rfl
@[simp, grind =] lemma elemSymmPolyCube_zero (n : ℕ) (x : Ω[Fin n]) :
    elemSymmPolyCube n 0 x = 1 := elemSymmRaw_zero n x
@[simp, grind =] lemma elemSymmPolyCube_one (n : ℕ) (x : Ω[Fin n]) :
    elemSymmPolyCube n 1 x = rademacherSum n x := elemSymmRaw_one n x
lemma elemSymmPolyCube_eq_zero_of_lt {n l : ℕ} (hl : n < l) (x : Ω[Fin n]) :
    elemSymmPolyCube n l x = 0 := elemSymmRaw_eq_zero_of_lt hl x
/-- Walsh–Fourier coefficients of `elemSymmPolyCube`: $\widehat{f_l}(S) = \mathbf{1}_{|S| = l}$. -/
@[simp, grind =] theorem fourierCoeff_elemSymmPolyCube (n l : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (elemSymmPolyCube n l) S = if S.card = l then 1 else 0 :=
  fourierCoeff_elemSymmRaw n l S
/-- `elemSymmPolyCube n l` belongs to `walshLowSubspace n l`. -/
@[simp] theorem elemSymmPolyCube_mem_walshLowSubspace (n l : ℕ) :
    elemSymmPolyCube n l ∈ walshLowSubspace n l := hasFourierDegreeLE_elemSymmRaw n l
/-- Exact pairing with elementary symmetric polynomials (`main.tex:421`):
$\langle f_l, h \rangle = (\mathrm{Rad}_l h)(1, \dots, 1)$. -/
@[simp] theorem cubeInner_elemSymmPolyCube_eq_fourierLevelProj (n l : ℕ) (h : Ω[Fin n] → ℝ) :
    cubeInner (elemSymmPolyCube n l) h = fourierLevelProj l h (fun _ ↦ false) := by
  rw [plancherel, fourierLevelProj_def]; simp_rw [fourierCoeff_elemSymmPolyCube]
  have hw : ∀ S : Finset (Fin n), walshChar S (fun _ ↦ false) = 1 := fun S ↦ by
    simp [walshChar_def, CommunicationComplexity.boolSign_false]
  simp_rw [hw, mul_one, ← Finset.univ_filter_card_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; by_cases hS : S.card = l <;> simp [hS]

end FourierVecAndElemSymm

/-! ### 6. Concrete Non-Vacuity Witnesses on `Fin 3 → Bool` -/

section Witnesses

private def fin3BoolEquiv : Ω[Fin 3] ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c⟩; rfl

private lemma sum_fin3Bool (φ : Ω[Fin 3] → ℝ) :
    (@Finset.sum Ω[Fin 3] ℝ _ (@Finset.univ Ω[Fin 3] instFintypeBoolCube) φ) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, φ ![a, b, c] := by
  have hu : (@Finset.univ Ω[Fin 3] instFintypeBoolCube) = (@Finset.univ Ω[Fin 3] Pi.instFintype) :=
    by ext x; simp [@Finset.mem_univ _ Pi.instFintype]
  rw [hu, Fintype.sum_equiv fin3BoolEquiv φ (fun p ↦ φ ![p.1, p.2.1, p.2.2]) (fun x ↦ by
    dsimp [fin3BoolEquiv]; congr 1; ext i; fin_cases i <;> rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Fintype.sum_prod_type]

private lemma cubeELpNorm_one_eq_sum_fin3 (φ : Ω[Fin 3] → ℝ) :
    cubeELpNorm 1 φ = (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, |φ ![a, b, c]|) / 8 := by
  rw [cubeELpNorm_one_eq, cubeExpect_def, Fintype.card_fin, sum_fin3Bool]; norm_num

/-- Concrete $L^1$ tail-distance witness on `Fin 3 → Bool`:
`tailInfDist 3 1 1 (rademacherSum 3) = 1 < 3 / 2 = cubeELpNorm 1 (rademacherSum 3)`. -/
theorem tailInfDist_fin_three_witness :
    tailInfDist 3 1 1 (rademacherSum 3) = 1 ∧ 1 < cubeELpNorm 1 (rademacherSum 3) := by
  have h1_mem : rademacherSum 3 ∈ walshLowSubspace 3 1 := hasFourierDegreeLE_rademacherSum 3
  have h1_ne : rademacherSum 3 ≠ 0 := fun hz ↦ by
    have h0 := congrFun hz (fun _ ↦ false)
    simp [rademacherSum_def, CommunicationComplexity.boolSign_false] at h0
  have hnorm_S : ‖rademacherSum 3‖ = 3 := le_antisymm
    ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun x ↦ by
      rw [Real.norm_eq_abs, rademacherSum_def]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp))
    (by simpa [Real.norm_eq_abs, rademacherSum_def, CommunicationComplexity.boolSign_false] using
      norm_le_pi_norm (rademacherSum 3) (fun _ ↦ false))
  have hinner_S : cubeInner (rademacherSum 3) (rademacherSum 3) = 3 := by
    rw [cubeInner_def, show (fun x ↦ rademacherSum 3 x * rademacherSum 3 x) =
      fun x ↦ rademacherSum 3 x ^ 2 by funext x; ring,
      ← cubeLpNorm_two_sq, cubeLpNorm_two_rademacherSum]; norm_num
  have hlow : 1 ≤ tailInfDist 3 1 1 (rademacherSum 3) := by
    have hdiv := abs_cubeInner_div_norm_le_tailInfDist (f := rademacherSum 3) h1_mem h1_ne
    rwa [hinner_S, hnorm_S, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_self (by norm_num)] at hdiv
  have hupp : tailInfDist 3 1 1 (rademacherSum 3) ≤ 1 := by
    refine (tailInfDist_le ((walshTailSubspace 3 1).neg_mem
      (walshChar_mem_walshTailSubspace (S := (Finset.univ : Finset (Fin 3)))
        (by decide)))).trans_eq ?_
    rw [cubeELpNorm_one_eq_sum_fin3]
    simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, Fintype.sum_bool, rademacherSum_def,
      Fin.sum_univ_three, walshChar_def, Fin.prod_univ_three,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hval_S : cubeELpNorm 1 (rademacherSum 3) = 3 / 2 := by
    rw [cubeELpNorm_one_eq_sum_fin3]
    simp only [Fintype.sum_bool, rademacherSum_def, Fin.sum_univ_three,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  exact ⟨le_antisymm hupp hlow, by rw [hval_S]; norm_num⟩

/-- Concrete moment comparison witness on `Fin 3 → Bool`:
$1 < 2^{1/4} \le \mathsf{M}_{2, 4}(1) \le \sqrt{3}$ and
$1 < \sqrt{2} \le \mathsf{M}_{1, 2}(1) \le 3$. -/
theorem momentCompConst_fin_three_witness :
    1 < momentCompConst 2 4 1 ∧ momentCompConst 2 4 1 ≤ Real.sqrt 3 ∧
      1 < momentCompConst 1 2 1 ∧ momentCompConst 1 2 1 ≤ 3 := by
  let f : Ω[Fin 3] → ℝ := fun x ↦ 1 + walshChar ({0} : Finset (Fin 3)) x
  have hf_deg : HasFourierDegreeLE 1 f :=
    (hasFourierDegreeLE_const 1 1).add (hasFourierDegreeLE_walshChar (by simp))
  have hf_eq : f = fun x ↦ (1 : ℝ) + ∑ i : Fin 3, (if i = 0 then (1 : ℝ) else 0) *
      CommunicationComplexity.boolSign (x i) := by ext x; simp [f, walshChar_singleton]
  have hf2_sq : cubeELpNorm 2 f ^ 2 = 2 := by
    rw [cubeELpNorm_two_sq, hf_eq, cubeExpect_affine_sq]; norm_num
  have hf4_pow : cubeELpNorm 4 f ^ 4 = 8 := by
    rw [cubeELpNorm_eq_cubeLpNorm (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
      ← Real.rpow_natCast (cubeLpNorm 4 f) 4, show ((4 : ℕ) : ℝ) = 4 by norm_num,
      cubeLpNorm_rpow (by norm_num), show (fun x : Ω[Fin 3] ↦ |f x| ^ (4 : ℝ)) = fun x ↦ f x ^ 4
        from funext fun x ↦ by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul],
      hf_eq, cubeExpect_affine_pow_four]; norm_num
  have hf2_eq : cubeELpNorm 2 f = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (cubeELpNorm_nonneg 2 f), hf2_sq]
  have hf_lt : cubeELpNorm 2 f < cubeELpNorm 4 f := by
    have hpow : cubeELpNorm 2 f ^ 4 < cubeELpNorm 4 f ^ 4 := by
      rw [show cubeELpNorm 2 f ^ 4 = (cubeELpNorm 2 f ^ 2) ^ 2 by ring, hf2_sq, hf4_pow]; norm_num
    by_contra hnot
    exact hpow.not_ge (pow_le_pow_left₀ (cubeELpNorm_nonneg 4 f) (le_of_not_gt hnot) 4)
  have hm24 := HasFourierDegreeLE.cubeELpNorm_le_momentCompConst (p := 2) (q := 4) (by norm_num)
    (by norm_num) (by norm_num) (by decide) hf_deg
  have h24_gt : 1 < momentCompConst 2 4 1 := by
    rw [← mul_lt_mul_iff_left₀ (by rw [hf2_eq]; positivity : 0 < cubeELpNorm 2 f), one_mul]
    exact hf_lt.trans_le hm24
  have h24_le : momentCompConst 2 4 1 ≤ Real.sqrt 3 := by
    refine momentCompConst_le_of_forall (Real.sqrt_nonneg 3) fun _ g hg ↦ ?_
    rw [cubeELpNorm_eq_cubeLpNorm (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
      cubeELpNorm_two_eq, Real.sqrt_eq_rpow]
    simpa [show (4 : ℝ) - 1 = 3 by norm_num] using hg.cubeLpNorm_four_le_two
  have hf1_eq : cubeELpNorm 1 f = 1 := by
    rw [cubeELpNorm_one_eq_sum_fin3]
    simp only [f, Fintype.sum_bool, walshChar_singleton, CommunicationComplexity.boolSign_false,
      CommunicationComplexity.boolSign_true, Matrix.cons_val_zero]; norm_num
  have hm12 := HasFourierDegreeLE.cubeELpNorm_le_momentCompConst (p := 1) (q := 2) le_rfl
    (by norm_num) (by norm_num) (by decide) hf_deg
  have h12_gt : 1 < momentCompConst 1 2 1 := by
    rw [hf1_eq, hf2_eq, mul_one] at hm12
    exact (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two :
      (1 : ℝ) < Real.sqrt 2).trans_le hm12
  have h12_le : momentCompConst 1 2 1 ≤ 3 :=
    momentCompConst_le_of_forall (by norm_num) fun _ g hg ↦ by
      rw [cubeELpNorm_two_eq, cubeELpNorm_one_eq_cubeLpNorm]; simpa using hg.cubeLpNorm_two_le_one
  exact ⟨h24_gt, h24_le, h12_gt, h12_le⟩

/-- Concrete elementary symmetric pairing witness on `Fin 3 → Bool`:
$\langle f_2, 2 \chi_{\{0, 1\}} - 3 \chi_{\{1, 2\}} + 5 \chi_{\{0\}} \rangle =
(\mathrm{Rad}_2 h)(0) = -1$. -/
theorem cubeInner_elemSymmPolyCube_fin_three_witness :
    let h : Ω[Fin 3] → ℝ :=
      fun x ↦ 2 * walshChar {0, 1} x - 3 * walshChar {1, 2} x + 5 * walshChar {0} x
    cubeInner (elemSymmPolyCube 3 2) h = fourierLevelProj 2 h (fun _ ↦ false) ∧
      cubeInner (elemSymmPolyCube 3 2) h = -1 := by
  intro h; refine ⟨cubeInner_elemSymmPolyCube_eq_fourierLevelProj 3 2 h, ?_⟩
  rw [cubeInner_elemSymmPolyCube_eq_fourierLevelProj, fourierLevelProj_def]
  have hcoeff : ∀ S : Finset (Fin 3), fourierCoeff h S = (if S = {0, 1} then 2 else 0) -
      (if S = {1, 2} then 3 else 0) + (if S = {0} then 5 else 0) := fun S ↦ by
    dsimp only [h]
    rw [fourierCoeff_add, fourierCoeff_sub, fourierCoeff_smul, fourierCoeff_smul,
      fourierCoeff_smul, fourierCoeff_walshChar, fourierCoeff_walshChar, fourierCoeff_walshChar]
    simp [eq_comm]
  simp_rw [show ∀ S : Finset (Fin 3), walshChar S (fun _ ↦ false) = 1 from fun S ↦ by
    simp [walshChar_def, CommunicationComplexity.boolSign_false], mul_one, hcoeff]
  rw [show (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hne : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} ∧ ({0, 1} : Finset (Fin 3)) ≠ {0} ∧
      ({0, 2} : Finset (Fin 3)) ≠ {0, 1} ∧ ({0, 2} : Finset (Fin 3)) ≠ {1, 2} ∧
      ({0, 2} : Finset (Fin 3)) ≠ {0} ∧ ({1, 2} : Finset (Fin 3)) ≠ {0, 1} ∧
      ({1, 2} : Finset (Fin 3)) ≠ {0} := by decide
  simp [hne]; norm_num

end Witnesses

end BooleanFunction.WalshTail
