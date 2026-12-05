module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Carmenate, Paul Bosch, Juan E.
   Nápoles, José M. Sigarreta, "Generalized Bernoulli Differential Equation", arXiv:2307.15755
   (v1), https://arxiv.org/abs/2307.15755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.ExistUnique
public import Papers.arxiv_2307_15755.GenLocalIntegral

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vector-Valued Generalized Fractional Integrals and Multi-Order Picard Theorem

Formalizes the Banach-space generalized local fractional integral operator $J_{T, a}^\alpha$, its
two fundamental theorems of calculus, and the multi-order Picard–Lindelöf local and global
existence and uniqueness theorems (`Lemma 1`, `\label{t:Picard}`) from Section 2.1 of Carmenate,
Bosch, Nápoles, and Sigarreta, *Generalized Bernoulli Differential Equation*
(`arXiv:2307.15755v1`).

## Main declarations

* `genLocalIntegralVec`, `genLocalIntegralVec_def`, `genLocalIntegralVec_apply`,
  `genLocalIntegralVec_self`, `intervalIntegrable_inv_smul_of_continuousOn`,
  `hasGenLocalDerivWithinAt_genLocalIntegralVec`,
  `genLocalIntegralVec_of_hasGenLocalDerivWithinAt`:
  vector-valued generalized local fractional integral operator and fundamental theorems of
  calculus in a Banach space.
* `IsMultiOrderGenLocalSol`, `isMultiOrderGenLocalSol_def`, `isMultiOrderGenLocalSol_iff`,
  `scaledVectorField`, `isMultiOrderGenLocalSol_iff_hasDerivWithinAt`:
  multi-order generalized fractional differential system predicate and equivalence with first-order
  ordinary differential systems on `EuclideanSpace ℝ (Fin n)`.
* `existsUnique_multiOrderGenLocalIVP_local`, `existsUnique_multiOrderGenLocalIVP_global`:
  local and global multi-order Picard–Lindelöf existence and uniqueness theorems (`Lemma 1`).

## Source correspondence

* `main.tex` (`arXiv:2307.15755v1`, Section 2.1, lines 526–541):
  * `Lemma 1` (`\label{t:Picard}`, lines 528–540): `genLocalIntegralVec`,
    `IsMultiOrderGenLocalSol`, `existsUnique_multiOrderGenLocalIVP_local`,
    `existsUnique_multiOrderGenLocalIVP_global`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15755

open Filter MeasureTheory Metric Set
open scoped Interval NNReal Topology

/-! ### 1. Vector-Valued Generalized Fractional Integral Operator -/

section VectorIntegral

/-- Vector-valued generalized local fractional integral operator
`J_{T, a}^α g t = ∫ ω in a..t, (T ω α)⁻¹ • g ω` in a Banach space `E`. -/
noncomputable def genLocalIntegralVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → ℝ → ℝ) (α a : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  ∫ ω in a..t, (T ω α)⁻¹ • g ω

/-- Definitional unfolding formula for `genLocalIntegralVec`. -/
theorem genLocalIntegralVec_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → ℝ → ℝ) (α a : ℝ) (g : ℝ → E) (t : ℝ) :
    genLocalIntegralVec T α a g t = ∫ ω in a..t, (T ω α)⁻¹ • g ω := rfl

/-- Pointwise evaluation formula for `genLocalIntegralVec`. -/
@[simp, grind =]
theorem genLocalIntegralVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → ℝ → ℝ) (α a : ℝ) (g : ℝ → E) (t : ℝ) :
    genLocalIntegralVec T α a g t = ∫ ω in a..t, (T ω α)⁻¹ • g ω := rfl

/-- Evaluating `genLocalIntegralVec T α a g` at the basepoint `a` yields `0`. -/
theorem genLocalIntegralVec_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → ℝ → ℝ) (α a : ℝ) (g : ℝ → E) :
    genLocalIntegralVec T α a g a = 0 := by
  simp [genLocalIntegralVec_apply]

/-- Interval integrability of `(T ω α)⁻¹ • g ω` for continuous `g` and nonvanishing continuous
kernel `T · α` on an interval `I`. -/
theorem intervalIntegrable_inv_smul_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → ℝ → ℝ} {α a t : ℝ} {g : ℝ → E} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I)
    (hg : ContinuousOn g I) (hTcont : ContinuousOn (fun ω ↦ T ω α) I)
    (hTne : ∀ ω ∈ I, T ω α ≠ 0) :
    IntervalIntegrable (fun ω ↦ (T ω α)⁻¹ • g ω) volume a t :=
  (((hTcont.inv₀ hTne).mono (hI.uIcc_subset ha ht)).smul
    (hg.mono (hI.uIcc_subset ha ht))).intervalIntegrable

private lemma ordConnected_nontrivial_dichotomy {I : Set ℝ} {t : ℝ} (hIn : I.Nontrivial) :
    (∃ r ∈ I, ∃ s ∈ I, r < t ∧ t < s) ∨
      ((∃ s ∈ I, t < s) ∧ I ⊆ Set.Ici t) ∨
      ((∃ r ∈ I, r < t) ∧ I ⊆ Set.Iic t) := by
  by_cases hlt : ∃ r ∈ I, r < t
  · by_cases hgt : ∃ s ∈ I, t < s
    · obtain ⟨r, hr, hrt⟩ := hlt
      obtain ⟨s, hs, hts⟩ := hgt
      exact Or.inl ⟨r, hr, s, hs, hrt, hts⟩
    · refine Or.inr (Or.inr ⟨hlt, fun y hy ↦ le_of_not_gt fun hty ↦ hgt ⟨y, hy, hty⟩⟩)
  · obtain ⟨u, hu, hut⟩ := hIn.exists_ne t
    have htu : t < u := lt_of_le_of_ne (le_of_not_gt fun hut' ↦ hlt ⟨u, hu, hut'⟩) hut.symm
    exact Or.inr (Or.inl ⟨⟨u, hu, htu⟩, fun y hy ↦ le_of_not_gt fun hyt ↦ hlt ⟨y, hy, hyt⟩⟩)

private lemma hasDerivWithinAt_integral_of_continuousOn_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → E} {a b c t : ℝ} (hab : a ≤ b) (hc : c ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hφ : ContinuousOn φ (Set.Icc a b)) :
    HasDerivWithinAt (fun x ↦ ∫ ω in c..x, φ ω) (φ t) (Set.Icc a b) t := by
  let p : ℝ → ℝ := fun ω ↦ (Set.projIcc a b hab ω : ℝ)
  have hp_mem : ∀ ω : ℝ, p ω ∈ Set.Icc a b := fun ω ↦ (Set.projIcc a b hab ω).2
  have hp_eq : ∀ ω ∈ Set.Icc a b, p ω = ω := fun ω hω ↦
    congrArg Subtype.val (Set.projIcc_of_mem hab hω)
  let ψ : ℝ → E := fun ω ↦ φ (p ω)
  have hψ_cont : Continuous ψ :=
    hφ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) hp_mem
  have hψ_int : IntervalIntegrable ψ volume c t := hψ_cont.intervalIntegrable c t
  have hder := (intervalIntegral.integral_hasDerivAt_right hψ_int
    ⟨Set.univ, univ_mem, hψ_cont.aestronglyMeasurable⟩
    hψ_cont.continuousAt).hasDerivWithinAt (s := Set.Icc a b)
  rw [show ψ t = φ t by (simp [ψ, hp_eq t ht])] at hder
  have hint_eq : ∀ x ∈ Set.Icc a b, (∫ ω in c..x, ψ ω) = ∫ ω in c..x, φ ω := fun x hx ↦
    intervalIntegral.integral_congr fun ω hω ↦
      congrArg φ (hp_eq ω (ordConnected_Icc.uIcc_subset hc hx hω))
  exact hder.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun x hx ↦ (hint_eq x hx).symm) (hint_eq t ht).symm

/-- Generalized local derivative of the vector-valued integral `genLocalIntegralVec T α a g` on
an interval `I` for `0 < α ≤ 1`. -/
theorem hasGenLocalDerivWithinAt_genLocalIntegralVec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → ℝ → ℝ} {α a t : ℝ} {g : ℝ → E} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hg : ContinuousOn g I) :
    HasGenLocalDerivWithinAt T α (genLocalIntegralVec T α a g) I (g t) t := by
  have hTne : ∀ ω ∈ I, T ω α ≠ 0 := fun ω hω ↦ (hTpos ω hω).ne'
  let φ : ℝ → E := fun ω ↦ (T ω α)⁻¹ • g ω
  have hφ_cont : ContinuousOn φ I := (hTcont.inv₀ hTne).smul hg
  have hφ_int : IntervalIntegrable φ volume a t :=
    intervalIntegrable_inv_smul_of_continuousOn hI ha ht hg hTcont hTne
  refine (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt ht hα0 hα1 (hTpos t ht)).mpr ?_
  change HasDerivWithinAt (fun x ↦ ∫ ω in a..x, φ ω) (φ t) I t
  by_cases hIn : I.Nontrivial
  · rcases ordConnected_nontrivial_dichotomy hIn (t := t) with
        ⟨r, hr, s, hs, hrt, hts⟩ | ⟨⟨s, hs, hts⟩, hsub_ici⟩ | ⟨⟨r, hr, hrt⟩, hsub_iic⟩
    · have hIoo : Set.Ioo r s ⊆ I := Ioo_subset_Icc_self.trans (hI.out hr hs)
      exact (intervalIntegral.integral_hasDerivAt_right hφ_int
        ⟨Set.Ioo r s, Ioo_mem_nhds hrt hts,
          (hφ_cont.mono hIoo).aestronglyMeasurable measurableSet_Ioo⟩
        ((hφ_cont t ht).continuousAt (mem_nhds_iff.mpr ⟨_, hIoo, isOpen_Ioo, hrt, hts⟩))
        ).hasDerivWithinAt
    · let b : ℝ := max a s
      have hb_mem : b ∈ I := max_rec' (fun x ↦ x ∈ I) ha hs
      have htb : t < b := hts.trans_le (le_max_right a s)
      have ha_mem : a ∈ Set.Icc t b := ⟨hsub_ici ha, le_max_left a s⟩
      have hder := hasDerivWithinAt_integral_of_continuousOn_Icc htb.le ha_mem
        ⟨le_rfl, htb.le⟩ (hφ_cont.mono (hI.out ht hb_mem))
      exact hder.mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (Filter.inter_mem (s := I) (t := Set.Iio b) self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds htb)))
        fun x hx ↦ ⟨hsub_ici hx.1, hx.2.le⟩)
    · let c : ℝ := min a r
      have hc_mem : c ∈ I := min_rec' (fun x ↦ x ∈ I) ha hr
      have hct : c < t := (min_le_right a r).trans_lt hrt
      have ha_mem : a ∈ Set.Icc c t := ⟨min_le_left a r, hsub_iic ha⟩
      have hder := hasDerivWithinAt_integral_of_continuousOn_Icc hct.le ha_mem
        ⟨hct.le, le_rfl⟩ (hφ_cont.mono (hI.out hc_mem ht))
      exact hder.mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (Filter.inter_mem (s := I) (t := Set.Ioi c) self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Ioi_mem_nhds hct)))
        fun x hx ↦ ⟨hx.2.le, hsub_iic hx.1⟩)
  · rw [Set.not_nontrivial_iff] at hIn
    rw [hasDerivWithinAt_iff_tendsto_slope,
      Set.sdiff_eq_empty.mpr fun y hy ↦ Set.mem_singleton_iff.mpr (hIn hy ht), nhdsWithin_empty]
    exact tendsto_bot

/-- Fundamental theorem of calculus for `genLocalIntegralVec`: integrating `G_T^α f` from `a` to
`t` recovers `f t - f a` when `0 < α ≤ 1`. -/
theorem genLocalIntegralVec_of_hasGenLocalDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → ℝ → ℝ} {α a t : ℝ} {f g : ℝ → E} {I : Set ℝ}
    (hI : I.OrdConnected) (ha : a ∈ I) (ht : t ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hTcont : ContinuousOn (fun ω ↦ T ω α) I) (hTpos : ∀ ω ∈ I, 0 < T ω α)
    (hf : ∀ ω ∈ I, HasGenLocalDerivWithinAt T α f I (g ω) ω)
    (hg : ContinuousOn g I) :
    genLocalIntegralVec T α a g t = f t - f a := by
  have hint := intervalIntegrable_inv_smul_of_continuousOn hI ha ht hg hTcont
    fun ω hω ↦ (hTpos ω hω).ne'
  have hderiv : ∀ ω ∈ I, HasDerivWithinAt f ((T ω α)⁻¹ • g ω) I ω := fun ω hω ↦
    (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt hω hα0 hα1 (hTpos ω hω)).mp (hf ω hω)
  have hfcontI : ContinuousOn f I := fun ω hω ↦ (hderiv ω hω).continuousWithinAt
  have hfcont : ContinuousOn f [[a, t]] := hfcontI.mono (hI.uIcc_subset ha ht)
  have hder_open : ∀ ω ∈ Set.Ioo (min a t) (max a t),
      HasDerivAt f ((T ω α)⁻¹ • g ω) ω := by
    intro ω hω
    have hsub : Set.Ioo (min a t) (max a t) ⊆ I :=
      Ioo_subset_Icc_self.trans (hI.uIcc_subset ha ht)
    exact (hderiv ω (hsub hω)).hasDerivAt (mem_nhds_iff.mpr ⟨_, hsub, isOpen_Ioo, hω⟩)
  rw [genLocalIntegralVec_apply]
  rcases le_total a t with hat | hta
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat
      (by simpa [Set.uIcc_of_le hat] using hfcont)
      (fun ω hω ↦ hder_open ω (by simpa [min_eq_left hat, max_eq_right hat] using hω)) hint
  · rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hta
        (by simpa [Set.uIcc_of_ge hta] using hfcont)
        (fun ω hω ↦ hder_open ω (by simpa [min_eq_right hta, max_eq_left hta] using hω))
        hint.symm, neg_sub]

end VectorIntegral

/-! ### 2. Multi-Order Fractional Differential Systems and Picard–Lindelöf Theorems -/

section Picard

/-- A curve `x : ℝ → EuclideanSpace ℝ (Fin n)` solves the multi-order generalized local
fractional system `G_T^{α_j} x_j(t) = F_j(t, x(t))` (`1 ≤ j ≤ n`) on `J`. -/
def IsMultiOrderGenLocalSol {n : ℕ} (T : ℝ → ℝ → ℝ) (α : Fin n → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t ∈ J, ∀ j : Fin n, HasGenLocalDerivWithinAt T (α j) (fun s ↦ x s j) J (F t (x t) j) t

/-- Definitional unfolding formula for `IsMultiOrderGenLocalSol`. -/
theorem isMultiOrderGenLocalSol_def {n : ℕ} (T : ℝ → ℝ → ℝ) (α : Fin n → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsMultiOrderGenLocalSol T α F J x ↔
      ∀ t ∈ J, ∀ j : Fin n, HasGenLocalDerivWithinAt T (α j) (fun s ↦ x s j) J (F t (x t) j) t :=
  Iff.rfl

/-- Pointwise coordinate characterization of `IsMultiOrderGenLocalSol`. -/
@[simp, grind =]
theorem isMultiOrderGenLocalSol_iff {n : ℕ} (T : ℝ → ℝ → ℝ) (α : Fin n → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsMultiOrderGenLocalSol T α F J x ↔
      ∀ t ∈ J, ∀ j : Fin n, HasGenLocalDerivWithinAt T (α j) (fun s ↦ x s j) J (F t (x t) j) t :=
  Iff.rfl

private lemma hasDerivWithinAt_euclidean_iff_coord {n : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {J : Set ℝ} {t : ℝ} :
    HasDerivWithinAt x v J t ↔
      ∀ j : Fin n, HasDerivWithinAt (fun s ↦ x s j) (v j) J t := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
      e.toContinuousLinearMap).hasFDerivWithinAt.comp_hasDerivWithinAt t h (Set.mapsTo_univ x J))
  · have hpi : HasDerivWithinAt (fun s ↦ e (x s)) (e v) J t := by
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
      have hpi_eq : ContinuousLinearMap.toSpanSingleton ℝ (e v) =
          ContinuousLinearMap.pi fun j : Fin n ↦ ContinuousLinearMap.toSpanSingleton ℝ (v j) := by
        ext c
        simp [e]
      rw [hpi_eq]
      exact hasFDerivWithinAt_pi.mpr fun j ↦ (h j).hasFDerivWithinAt
    have hcomp := e.symm.hasFDerivWithinAt.comp_hasDerivWithinAt t hpi
      (Set.mapsTo_univ (fun s ↦ e (x s)) J)
    convert hcomp using 1
    · ext s; simp [e]
    · exact (e.symm_apply_apply v).symm

/-- Kernel-rescaled vector field `(t, y) ↦ ((T t (α j))⁻¹ * F t y j)_j` on
`EuclideanSpace ℝ (Fin n)` associated with a multi-order generalized local fractional system. -/
noncomputable def scaledVectorField {n : ℕ} (T : ℝ → ℝ → ℝ) (α : Fin n → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ (T t (α j))⁻¹ * F t y j)

/-- Definitional unfolding formula for `scaledVectorField`. -/
theorem scaledVectorField_def {n : ℕ} (T : ℝ → ℝ → ℝ) (α : Fin n → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    scaledVectorField T α F t y =
      WithLp.toLp 2 (fun j : Fin n ↦ (T t (α j))⁻¹ * F t y j) :=
  rfl

/-- Coordinatewise evaluation formula for `scaledVectorField`. -/
@[simp, grind =]
theorem scaledVectorField_apply {n : ℕ} (T : ℝ → ℝ → ℝ) (α : Fin n → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    scaledVectorField T α F t y j = (T t (α j))⁻¹ * F t y j :=
  rfl

/-- For `0 < α_j ≤ 1` with positive kernel `T · (α j)` on `J`, a curve solves the multi-order
generalized local fractional system `G_T^{α_j} x_j = F_j(t, x)` on `J` if and only if it solves the
first-order ordinary differential equation `x' = scaledVectorField T α F t (x t)` on `J`. -/
theorem isMultiOrderGenLocalSol_iff_hasDerivWithinAt {n : ℕ} {T : ℝ → ℝ → ℝ}
    {α : Fin n → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα0 : ∀ j : Fin n, 0 < α j) (hα1 : ∀ j : Fin n, α j ≤ 1)
    (hTpos : ∀ j : Fin n, ∀ ω ∈ J, 0 < T ω (α j)) :
    IsMultiOrderGenLocalSol T α F J x ↔
      ∀ t ∈ J, HasDerivWithinAt x (scaledVectorField T α F t (x t)) J t := by
  simp only [isMultiOrderGenLocalSol_iff, hasDerivWithinAt_euclidean_iff_coord]
  refine ⟨fun h t ht j ↦ ?_, fun h t ht j ↦ ?_⟩
  · simpa [scaledVectorField, inv_mul_eq_div] using
      (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht (hα0 j) (hα1 j)
        (hTpos j t ht)).mp (h t ht j)
  · exact (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht (hα0 j) (hα1 j)
      (hTpos j t ht)).mpr (by simpa [scaledVectorField, inv_mul_eq_div] using h t ht j)

private lemma scaledVectorField_continuousOn {n : ℕ} {T : ℝ → ℝ → ℝ} {α : Fin n → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set ℝ} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hTcont : ∀ j : Fin n, ContinuousOn (fun ω ↦ T ω (α j)) S)
    (hTpos : ∀ j : Fin n, ∀ ω ∈ S, 0 < T ω (α j))
    (hFcont : ContinuousOn (Function.uncurry F) (S ×ˢ W)) :
    ContinuousOn (Function.uncurry (scaledVectorField T α F)) (S ×ˢ W) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  refine e.symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun j ↦ ?_)
  have hcoord : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ e (Function.uncurry F p) j)
      (S ×ˢ W) :=
    (continuous_apply j).comp_continuousOn (e.continuous.comp_continuousOn hFcont)
  exact (((hTcont j).inv₀ fun ω hω ↦ (hTpos j ω hω).ne').comp continuous_fst.continuousOn
    fun p hp ↦ (Set.mem_prod.mp hp).1).mul hcoord

private lemma scaledVectorField_lipschitzOnWith {n : ℕ} {T : ℝ → ℝ → ℝ} {α : Fin n → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set ℝ} {W : Set (EuclideanSpace ℝ (Fin n))} {K : ℝ≥0}
    (hTcont : ∀ j : Fin n, ContinuousOn (fun ω ↦ T ω (α j)) S)
    (hTpos : ∀ j : Fin n, ∀ ω ∈ S, 0 < T ω (α j))
    (hS : IsCompact S)
    (hFlip : ∀ t ∈ S, LipschitzOnWith K (F t) W) :
    ∃ K' : ℝ≥0, ∀ t ∈ S, LipschitzOnWith K' (scaledVectorField T α F t) W := by
  have hM_j : ∀ j : Fin n, ∃ M : ℝ≥0, ∀ t ∈ S, (T t (α j))⁻¹ ≤ (M : ℝ) := fun j ↦ by
    obtain ⟨B, hB⟩ := (hS.image_of_continuousOn
      ((hTcont j).inv₀ fun ω hω ↦ (hTpos j ω hω).ne')).bddAbove
    exact ⟨Real.toNNReal (max B 0), fun t ht ↦
      (hB ⟨t, ht, rfl⟩).trans ((le_max_left B 0).trans (Real.le_coe_toNNReal _))⟩
  choose M hM using hM_j
  let Mmax : ℝ≥0 := Finset.univ.sup M
  let C : ℝ≥0 := Real.toNNReal (Real.sqrt n) * Mmax * K
  refine ⟨C, fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin n, ‖(scaledVectorField T α F t y - scaledVectorField T α F t z) j‖ ^ 2 ≤
      ((Mmax : ℝ) * (K : ℝ) * dist y z) ^ 2 * (n : ℝ) := by
    calc
      ∑ j : Fin n, ‖(scaledVectorField T α F t y - scaledVectorField T α F t z) j‖ ^ 2
        ≤ ∑ _j : Fin n, ((Mmax : ℝ) * (K : ℝ) * dist y z) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hdiff : (scaledVectorField T α F t y - scaledVectorField T α F t z) j =
              (T t (α j))⁻¹ * (F t y j - F t z j) := by simp [scaledVectorField, mul_sub]
          rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hTpos j t ht))]
          have h1 : |F t y j - F t z j| ≤ ‖F t y - F t z‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F t y - F t z) j
          have hcoord : |F t y j - F t z j| ≤ dist y z * (K : ℝ) :=
            h1.trans (by rw [← dist_eq_norm, mul_comm]; exact (hFlip t ht).dist_le_mul y hy z hz)
          have hMj : (T t (α j))⁻¹ ≤ (Mmax : ℝ) :=
            (hM j t ht).trans (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ j)))
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hTpos j t ht).le) (abs_nonneg _)),
              abs_of_nonneg (mul_nonneg (mul_nonneg Mmax.coe_nonneg K.coe_nonneg) dist_nonneg)]
            nlinarith [abs_nonneg (F t y j - F t z j), inv_nonneg.mpr (hTpos j t ht).le])
      _ = ((Mmax : ℝ) * (K : ℝ) * dist y z) ^ 2 * (n : ℝ) := by simp [mul_comm]
  have hnonneg : 0 ≤ (Mmax : ℝ) * (K : ℝ) * dist y z :=
    mul_nonneg (mul_nonneg Mmax.coe_nonneg K.coe_nonneg) dist_nonneg
  calc
    Real.sqrt (∑ j : Fin n, ‖(scaledVectorField T α F t y - scaledVectorField T α F t z) j‖ ^ 2)
      ≤ Real.sqrt (((Mmax : ℝ) * (K : ℝ) * dist y z) ^ 2 * (n : ℝ)) := Real.sqrt_le_sqrt hsum
    _ = ((Mmax : ℝ) * (K : ℝ) * dist y z) * Real.sqrt n := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnonneg]
    _ ≤ (C : ℝ) * dist y z := by
        have hle := mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal (Real.sqrt n)) hnonneg
        simpa only [C, NNReal.coe_mul, mul_assoc, mul_left_comm, mul_comm] using hle

private lemma eqOn_ode_Icc_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : ℝ → E → E} {s : Set E} {K' : ℝ≥0} {x y : ℝ → E} {c d t₀ : ℝ}
    (hct₀ : c ≤ t₀) (ht₀d : t₀ ≤ d)
    (hv : ∀ t ∈ Set.Icc c d, LipschitzOnWith K' (v t) s)
    (hx : ∀ t ∈ Set.Icc c d, HasDerivWithinAt x (v t (x t)) (Set.Icc c d) t ∧ x t ∈ s)
    (hy : ∀ t ∈ Set.Icc c d, HasDerivWithinAt y (v t (y t)) (Set.Icc c d) t ∧ y t ∈ s)
    (heq : x t₀ = y t₀) :
    Set.EqOn x y (Set.Icc c d) := by
  have hxcont : ContinuousOn x (Set.Icc c d) := fun t ht ↦ (hx t ht).1.continuousWithinAt
  have hycont : ContinuousOn y (Set.Icc c d) := fun t ht ↦ (hy t ht).1.continuousWithinAt
  rw [← Set.Icc_union_Icc_eq_Icc hct₀ ht₀d]
  refine Set.EqOn.union ?_ ?_
  · have hsub : Set.Icc c t₀ ⊆ Set.Icc c d := Set.Icc_subset_Icc_right ht₀d
    refine ODE_solution_unique_of_mem_Icc_left
      (fun t ht ↦ hv t (hsub (Set.Ioc_subset_Icc_self ht))) (hxcont.mono hsub)
      (fun t ht ↦ (hx t (hsub (Set.Ioc_subset_Icc_self ht))).1.mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioc_mem_nhdsLE ht.1)
          fun u hu ↦ ⟨hu.1.le, hu.2.trans (ht.2.trans ht₀d)⟩))
      (fun t ht ↦ (hx t (hsub (Set.Ioc_subset_Icc_self ht))).2) (hycont.mono hsub)
      (fun t ht ↦ (hy t (hsub (Set.Ioc_subset_Icc_self ht))).1.mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioc_mem_nhdsLE ht.1)
          fun u hu ↦ ⟨hu.1.le, hu.2.trans (ht.2.trans ht₀d)⟩))
      (fun t ht ↦ (hy t (hsub (Set.Ioc_subset_Icc_self ht))).2) heq
  · have hsub : Set.Icc t₀ d ⊆ Set.Icc c d := Set.Icc_subset_Icc_left hct₀
    refine ODE_solution_unique_of_mem_Icc_right
      (fun t ht ↦ hv t (hsub (Set.Ico_subset_Icc_self ht))) (hxcont.mono hsub)
      (fun t ht ↦ (hx t (hsub (Set.Ico_subset_Icc_self ht))).1.mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2)
          fun u hu ↦ ⟨(hct₀.trans ht.1).trans hu.1, hu.2.le⟩))
      (fun t ht ↦ (hx t (hsub (Set.Ico_subset_Icc_self ht))).2) (hycont.mono hsub)
      (fun t ht ↦ (hy t (hsub (Set.Ico_subset_Icc_self ht))).1.mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ico_mem_nhdsGE ht.2)
          fun u hu ↦ ⟨(hct₀.trans ht.1).trans hu.1, hu.2.le⟩))
      (fun t ht ↦ (hy t (hsub (Set.Ico_subset_Icc_self ht))).2) heq

private lemma glue_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {y₁ y₂ : ℝ → E} {c m d : ℝ} (hcm : c ≤ m) (hmd : m ≤ d)
    (hmatch : y₁ m = y₂ m)
    (hy₁ : ∀ t ∈ Set.Icc c m, HasDerivWithinAt y₁ (v t (y₁ t)) (Set.Icc c m) t)
    (hy₂ : ∀ t ∈ Set.Icc m d, HasDerivWithinAt y₂ (v t (y₂ t)) (Set.Icc m d) t) :
    ∀ t ∈ Set.Icc c d,
      HasDerivWithinAt (fun s ↦ if s ≤ m then y₁ s else y₂ s)
        (v t (if t ≤ m then y₁ t else y₂ t)) (Set.Icc c d) t := by
  let y : ℝ → E := fun s ↦ if s ≤ m then y₁ s else y₂ s
  intro t ht
  change HasDerivWithinAt y (v t (y t)) (Set.Icc c d) t
  rcases lt_trichotomy t m with hlt | rfl | hgt
  · have hyt : y t = y₁ t := ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h
    rw [hyt]
    exact ((hy₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Filter.inter_mem (s := Set.Icc c d) (t := Set.Iic m)
        self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hlt)))
        fun s hs ↦ ⟨hs.1.1, hs.2⟩)).congr_of_eventuallyEq
      (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
        exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h) hyt
  · have hym : y t = y₁ t := ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    have hym₂ : y t = y₂ t := hym.trans hmatch
    rw [← Set.Icc_union_Icc_eq_Icc hcm hmd]
    refine HasDerivWithinAt.union ?_ ?_
    · rw [hym]
      exact (hy₁ t ⟨hcm, le_rfl⟩).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h) hym
    · rw [hym₂]
      exact (hy₂ t ⟨le_rfl, hmd⟩).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ by
          rcases eq_or_lt_of_le hs.1 with rfl | hts
          · exact hym₂
          · exact ite_eq_right_iff.mpr fun h ↦ absurd hts (not_lt.mpr h)) hym₂
  · have hyt : y t = y₂ t := ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h)
    rw [hyt]
    exact ((hy₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Filter.inter_mem (s := Set.Icc c d) (t := Set.Ici m)
        self_mem_nhdsWithin (nhdsWithin_le_nhds (Ici_mem_nhds hgt)))
        fun s hs ↦ ⟨hs.2, hs.1.2⟩)).congr_of_eventuallyEq
      (by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
        exact ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt.mpr h)) hyt

private lemma exists_closedIcc_local_neighborhood {I : Set ℝ} {t₀ : ℝ}
    (hI : I.OrdConnected) (ht₀ : t₀ ∈ I) (hIn : I.Nontrivial) :
    ∃ a₀ b₀ h₀ : ℝ, a₀ ≤ t₀ ∧ t₀ ≤ b₀ ∧ a₀ < b₀ ∧ 0 < h₀ ∧
      Set.Icc a₀ b₀ ⊆ I ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ → Set.Icc (t₀ - h) (t₀ + h) ∩ I ⊆ Set.Icc a₀ b₀ := by
  rcases ordConnected_nontrivial_dichotomy hIn (t := t₀) with
      ⟨r, hr, s, hs, hrt, hts⟩ | ⟨⟨s, hs, hts⟩, hsub_ici⟩ | ⟨⟨r, hr, hrt⟩, hsub_iic⟩
  · refine ⟨r, s, min (t₀ - r) (s - t₀), hrt.le, hts.le, hrt.trans hts,
      lt_min (sub_pos.mpr hrt) (sub_pos.mpr hts), hI.out hr hs, fun h _ hh t ht ↦ ?_⟩
    exact ⟨by linarith [ht.1.1, hh.trans (min_le_left _ _)],
      by linarith [ht.1.2, hh.trans (min_le_right _ _)]⟩
  · exact ⟨t₀, s, s - t₀, le_rfl, hts.le, hts, sub_pos.mpr hts, hI.out ht₀ hs,
      fun h _ hh t ht ↦ ⟨hsub_ici ht.2, by linarith [ht.1.2]⟩⟩
  · exact ⟨r, t₀, t₀ - r, hrt.le, le_rfl, hrt, sub_pos.mpr hrt, hI.out hr ht₀,
      fun h _ hh t ht ↦ ⟨by linarith [ht.1.1], hsub_iic ht.2⟩⟩

private lemma genLocalFilter_singleton_eq_bot {T : ℝ → ℝ → ℝ} {α t₀ : ℝ}
    (hα : 0 < α) (hT : 0 < T t₀ α) :
    genLocalFilter T α {t₀} t₀ = ⊥ := by
  rw [genLocalFilter_def, ← Filter.empty_mem_iff_bot, mem_nhdsWithin]
  refine ⟨Set.univ, isOpen_univ, trivial, fun h hh ↦ ?_⟩
  have hceil : 0 < Nat.ceil α := Nat.ceil_pos.mpr hα
  have h1 := hh.2.2 1 (Finset.mem_range.mpr (by omega))
  simp only [Nat.cast_one, one_mul, Set.mem_singleton_iff] at h1
  exact hh.2.1 ((mul_eq_zero.mp (by linarith)).resolve_right hT.ne')

/-- **Multi-order Picard–Lindelöf local existence and uniqueness theorem** (`Lemma 1`,
`\label{t:Picard}`, local part): if `F` is continuous on an open neighborhood `U ×ˢ V` of
`(t₀, x₀) ∈ I ×ˢ Ω` and uniformly Lipschitz in `x ∈ V` for `t ∈ U`, and `T · (α j)` is continuous
and positive on `I` for `0 < α j ≤ 1`, then there exists `h > 0` such that the multi-order initial
value problem `G_T^{α_j} x_j = F_j(t, x)`, `x(t₀) = x₀` has a unique `V`-valued solution on
`[t₀ - h, t₀ + h] ∩ I` (lying inside `Ω`). -/
theorem existsUnique_multiOrderGenLocalIVP_local {n : ℕ} {T : ℝ → ℝ → ℝ} {α : Fin n → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {I U : Set ℝ} {Ω V : Set (EuclideanSpace ℝ (Fin n))} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hI : I.OrdConnected) (hΩ : IsOpen Ω) (ht₀ : t₀ ∈ I) (hx₀ : x₀ ∈ Ω)
    (hα0 : ∀ j : Fin n, 0 < α j) (hα1 : ∀ j : Fin n, α j ≤ 1)
    (hTcont : ∀ j : Fin n, ContinuousOn (fun ω ↦ T ω (α j)) I)
    (hTpos : ∀ j : Fin n, ∀ ω ∈ I, 0 < T ω (α j))
    (hU : IsOpen U) (ht₀U : t₀ ∈ U) (hV : IsOpen V) (hx₀V : x₀ ∈ V)
    (hFcont : ContinuousOn (Function.uncurry F) (U ×ˢ V))
    (hFlip : ∃ K : ℝ≥0, ∀ t ∈ U, LipschitzOnWith K (F t) V) :
    ∃ h > 0,
      (∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsMultiOrderGenLocalSol T α F (Set.Icc (t₀ - h) (t₀ + h) ∩ I) x ∧
          x t₀ = x₀ ∧ ∀ t ∈ Set.Icc (t₀ - h) (t₀ + h) ∩ I, x t ∈ V ∧ x t ∈ Ω) ∧
      ∀ x y : ℝ → EuclideanSpace ℝ (Fin n),
        IsMultiOrderGenLocalSol T α F (Set.Icc (t₀ - h) (t₀ + h) ∩ I) x → x t₀ = x₀ →
          (∀ t ∈ Set.Icc (t₀ - h) (t₀ + h) ∩ I, x t ∈ V) →
        IsMultiOrderGenLocalSol T α F (Set.Icc (t₀ - h) (t₀ + h) ∩ I) y → y t₀ = x₀ →
          (∀ t ∈ Set.Icc (t₀ - h) (t₀ + h) ∩ I, y t ∈ V) →
        Set.EqOn x y (Set.Icc (t₀ - h) (t₀ + h) ∩ I) := by
  by_cases hIn : I.Nontrivial
  · obtain ⟨a₀, b₀, h₀, ha₀, hb₀, hab₀, hh₀, hsubI, hcap⟩ :=
      exists_closedIcc_local_neighborhood hI ht₀ hIn
    obtain ⟨r₁, hr₁, hballU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ht₀U)
    obtain ⟨r₂, hr₂, hballVΩ⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp ((hV.inter hΩ).mem_nhds ⟨hx₀V, hx₀⟩)
    let r₁' : ℝ := min r₁ h₀
    have hr₁' : 0 < r₁' := lt_min hr₁ hh₀
    have hIccU : Set.Icc (t₀ - r₁') (t₀ + r₁') ⊆ U := fun t ht ↦ hballU (by
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [ht.1, min_le_left r₁ h₀], by linarith [ht.2, min_le_left r₁ h₀]⟩)
    let a : ℝ≥0 := ⟨r₂, hr₂.le⟩
    have hballV : Metric.closedBall x₀ a ⊆ V := hballVΩ.trans Set.inter_subset_left
    have hballΩ : Metric.closedBall x₀ a ⊆ Ω := hballVΩ.trans Set.inter_subset_right
    let pI : ℝ → ℝ := fun t ↦ (Set.projIcc a₀ b₀ hab₀.le t : ℝ)
    let Text : ℝ → ℝ → ℝ := fun t α' ↦ T (pI t) α'
    have hText_cont : ∀ j : Fin n, ContinuousOn (fun ω ↦ Text ω (α j))
        (Set.Icc (t₀ - r₁') (t₀ + r₁')) := fun j ↦
      ((hTcont j).mono hsubI).comp (continuous_subtype_val.comp continuous_projIcc).continuousOn
        fun t _ ↦ (Set.projIcc a₀ b₀ hab₀.le t).2
    have hText_pos : ∀ j : Fin n, ∀ ω ∈ Set.Icc (t₀ - r₁') (t₀ + r₁'), 0 < Text ω (α j) :=
      fun j ω _ ↦ hTpos j (pI ω) (hsubI (Set.projIcc a₀ b₀ hab₀.le ω).2)
    let Ftilde : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      scaledVectorField Text α F
    have hFt_cont : ContinuousOn (Function.uncurry Ftilde)
        (Set.Icc (t₀ - r₁') (t₀ + r₁') ×ˢ Metric.closedBall x₀ a) :=
      scaledVectorField_continuousOn hText_cont hText_pos (hFcont.mono (Set.prod_mono hIccU hballV))
    obtain ⟨K, hFK⟩ := hFlip
    obtain ⟨K', hFtK'⟩ := scaledVectorField_lipschitzOnWith hText_cont hText_pos isCompact_Icc
      fun t ht ↦ hFK t (hIccU ht)
    obtain ⟨B, hB⟩ := ((isCompact_Icc.prod (isCompact_closedBall x₀ a)).image_of_continuousOn
      hFt_cont.norm).bddAbove
    let L : ℝ≥0 := Real.toNNReal (max B 1)
    have hL_pos : (0 : ℝ≥0) < L :=
      Real.toNNReal_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right B 1))
    let h : ℝ := min r₁' ((a : ℝ) / (L : ℝ))
    have hh_pos : 0 < h := lt_min hr₁' (div_pos hr₂ hL_pos)
    have hsub_r₁' : Set.Icc (t₀ - h) (t₀ + h) ⊆ Set.Icc (t₀ - r₁') (t₀ + r₁') :=
      Set.Icc_subset_Icc (by linarith [min_le_left r₁' ((a : ℝ) / (L : ℝ))])
        (by linarith [min_le_left r₁' ((a : ℝ) / (L : ℝ))])
    let t₀_mem : Set.Icc (t₀ - h) (t₀ + h) := ⟨t₀, by linarith, by linarith⟩
    have hPL : IsPicardLindelof Ftilde t₀_mem x₀ a 0 L K' :=
      { lipschitzOnWith := fun t ht ↦ (hFtK' t (hsub_r₁' ht)).mono hballV
        continuousOn := fun y hy ↦
          hFt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨hsub_r₁' ht, hy⟩
        norm_le := fun t ht y hy ↦ (hB ⟨(t, y), ⟨hsub_r₁' ht, hy⟩, rfl⟩).trans
          ((le_max_left B 1).trans (Real.le_coe_toNNReal _))
        mul_max_le := by
          rw [NNReal.coe_zero, sub_zero, show (t₀_mem : ℝ) = t₀ from rfl,
            show max ((t₀ + h) - t₀) (t₀ - (t₀ - h)) = h by simp]
          exact (mul_le_mul_of_nonneg_left (min_le_right _ _) L.coe_nonneg).trans_eq
            (mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr hL_pos.ne')) }
    obtain ⟨α_fp, hα_fp⟩ := ODE.FunSpace.exists_isFixedPt_next hPL
      (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
    let x : ℝ → EuclideanSpace ℝ (Fin n) := α_fp.compProj
    have hxt₀ : x t₀ = x₀ := by
      calc
        x t₀ = α_fp t₀_mem := ODE.FunSpace.compProj_of_mem t₀_mem.2
        _ = ODE.FunSpace.next hPL (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
            α_fp t₀_mem := by rw [hα_fp]
        _ = x₀ := ODE.FunSpace.next_apply₀ _ _ _
    have hxderiv : ∀ t ∈ Set.Icc (t₀ - h) (t₀ + h),
        HasDerivWithinAt x (Ftilde t (x t)) (Set.Icc (t₀ - h) (t₀ + h)) t := fun t ht ↦
      (ODE.hasDerivWithinAt_picard_Icc t₀_mem.2 hPL.continuousOn_uncurry
        α_fp.continuous_compProj.continuousOn
        (fun _ _ ↦ α_fp.compProj_mem_closedBall hPL.mul_max_le) x₀ ht).congr_of_mem
        (fun t' ht' ↦ by
          calc
            x t' = α_fp ⟨t', ht'⟩ := ODE.FunSpace.compProj_of_mem ht'
            _ = ODE.FunSpace.next hPL (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
                α_fp ⟨t', ht'⟩ := by rw [hα_fp]
            _ = ODE.picard Ftilde (t₀_mem : ℝ) x₀ α_fp.compProj t' :=
                ODE.FunSpace.next_apply _ _ _) ht
    let J : Set ℝ := Set.Icc (t₀ - h) (t₀ + h) ∩ I
    have hJ_Icc : J ⊆ Set.Icc (t₀ - h) (t₀ + h) := Set.inter_subset_left
    have hJ_I : J ⊆ I := Set.inter_subset_right
    have hJ_ab : J ⊆ Set.Icc a₀ b₀ :=
      hcap h hh_pos ((min_le_left _ _).trans (min_le_right _ _))
    have hFtilde_eq : ∀ t ∈ J, ∀ y, Ftilde t y = scaledVectorField T α F t y := fun t ht y ↦ by
      have hproj : pI t = t := congrArg Subtype.val (Set.projIcc_of_mem hab₀.le (hJ_ab ht))
      simp only [Ftilde, scaledVectorField, Text, hproj]
    refine ⟨h, hh_pos, ⟨x, ?_, hxt₀, fun _ _ ↦
        ⟨hballV (α_fp.compProj_mem_closedBall hPL.mul_max_le),
          hballΩ (α_fp.compProj_mem_closedBall hPL.mul_max_le)⟩⟩, ?_⟩
    · rw [isMultiOrderGenLocalSol_iff_hasDerivWithinAt hα0 hα1 fun j ω hω ↦ hTpos j ω (hJ_I hω)]
      intro t ht; rw [← hFtilde_eq t ht]; exact (hxderiv t (hJ_Icc ht)).mono hJ_Icc
    · intro y₁ y₂ hy₁ hy₁₀ hy₁V hy₂ hy₂₀ hy₂V
      let c : ℝ := max (t₀ - h) a₀
      let d : ℝ := min (t₀ + h) b₀
      have hJ_eq_Icc : J = Set.Icc c d := by
        ext t
        refine ⟨fun ht ↦ ⟨max_le ht.1.1 (hJ_ab ht).1, le_min ht.1.2 (hJ_ab ht).2⟩, fun ht ↦ ?_⟩
        exact ⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩,
          hsubI ⟨(le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩⟩
      have hcd_sub : Set.Icc c d ⊆ Set.Icc (t₀ - r₁') (t₀ + r₁') :=
        hJ_eq_Icc ▸ hJ_Icc.trans hsub_r₁'
      change Set.EqOn y₁ y₂ J; rw [hJ_eq_Icc]
      change IsMultiOrderGenLocalSol T α F J y₁ at hy₁
      change IsMultiOrderGenLocalSol T α F J y₂ at hy₂
      change ∀ t ∈ J, y₁ t ∈ V at hy₁V
      change ∀ t ∈ J, y₂ t ∈ V at hy₂V
      rw [hJ_eq_Icc] at hy₁ hy₁V hy₂ hy₂V
      rw [isMultiOrderGenLocalSol_iff_hasDerivWithinAt hα0 hα1
        fun j ω hω ↦ hTpos j ω (hJ_I (hJ_eq_Icc ▸ hω))] at hy₁ hy₂
      refine eqOn_ode_Icc_of_lipschitzOnWith (v := scaledVectorField T α F) (s := V) (K' := K')
        (max_le (by linarith) ha₀) (le_min (by linarith) hb₀)
        (fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_)
        (fun t ht ↦ ⟨?_, hy₁V t ht⟩) (fun t ht ↦ ⟨?_, hy₂V t ht⟩) (hy₁₀.trans hy₂₀.symm)
      · have htJ : t ∈ J := hJ_eq_Icc ▸ ht
        rw [← hFtilde_eq t htJ u, ← hFtilde_eq t htJ v]
        exact (hFtK' t (hcd_sub ht)).dist_le_mul u hu v hv
      · exact hy₁ t ht
      · exact hy₂ t ht
  · rw [Set.not_nontrivial_iff] at hIn
    have hI_eq : I = {t₀} :=
      Set.Subset.antisymm (fun s hs ↦ hIn hs ht₀) (Set.singleton_subset_iff.mpr ht₀)
    have hJ_eq : Set.Icc (t₀ - 1) (t₀ + 1) ∩ I = {t₀} := by rw [hI_eq]; ext s; simp
    refine ⟨1, zero_lt_one, ⟨fun _ ↦ x₀, ?_, rfl, fun s hs ↦ ?_⟩, ?_⟩
    · rw [hJ_eq]; intro s hs j
      obtain rfl : t₀ = s := (Set.mem_singleton_iff.mp hs).symm
      rw [hasGenLocalDerivWithinAt_def, genLocalFilter_singleton_eq_bot (hα0 j) (hTpos j t₀ ht₀)]
      exact tendsto_bot
    · rw [hJ_eq] at hs; obtain rfl : t₀ = s := (Set.mem_singleton_iff.mp hs).symm; exact ⟨hx₀V, hx₀⟩
    · intro x y _ hx₀' _ _ hy₀' _; rw [hJ_eq]; intro s hs
      obtain rfl : t₀ = s := (Set.mem_singleton_iff.mp hs).symm; exact hx₀'.trans hy₀'.symm

private lemma exists_ode_Icc_small_step {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a b c d : ℝ} {K' : ℝ≥0} (hcd : c ≤ d) (hsub : Set.Icc c d ⊆ Set.Icc a b)
    (hstep : (K' : ℝ) * (d - c) ≤ 1 / 2)
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc a b ×ˢ Set.univ))
    (hv_lip : ∀ t ∈ Set.Icc a b, LipschitzWith K' (v t))
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin n), y c = y₀ ∧
      ∀ t ∈ Set.Icc c d, HasDerivWithinAt y (v t (y t)) (Set.Icc c d) t := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
    (hv_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨hsub ht, trivial⟩).norm).bddAbove
  let M₀ : ℝ≥0 := Real.toNNReal (max B 0)
  let δ : ℝ≥0 := Real.toNNReal (d - c)
  have hδ : (δ : ℝ) = d - c := Real.coe_toNNReal _ (sub_nonneg.mpr hcd)
  let R : ℝ≥0 := 2 * M₀ * δ + 1
  let L : ℝ≥0 := K' * R + M₀
  have hPL : IsPicardLindelof v ⟨c, Set.left_mem_Icc.mpr hcd⟩ y₀ R 0 L K' :=
    { lipschitzOnWith := fun t ht ↦ (hv_lip t (hsub ht)).lipschitzOnWith
      continuousOn := fun _ _ ↦ hv_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨hsub ht, trivial⟩
      norm_le := fun t ht z hz ↦ by
        have h1 : ‖v t z - v t y₀‖ ≤ (K' : ℝ) * (R : ℝ) :=
          ((hv_lip t (hsub ht)).dist_le_mul z y₀).trans
            (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) K'.coe_nonneg)
        have h2 : ‖v t y₀‖ ≤ (M₀ : ℝ) :=
          (hB ⟨t, ht, rfl⟩).trans ((le_max_left B 0).trans (Real.le_coe_toNNReal _))
        calc
          ‖v t z‖ ≤ ‖v t z - v t y₀‖ + ‖v t y₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (v t z - v t y₀) (v t y₀)
          _ ≤ (L : ℝ) := by simp only [L, NNReal.coe_add, NNReal.coe_mul]; linarith
      mul_max_le := by
        rw [NNReal.coe_zero, sub_zero,
          show max (d - c) (c - c) = d - c by (simp [sub_nonneg.mpr hcd])]
        have hKR : (K' : ℝ) * (R : ℝ) * (d - c) ≤ (1 / 2) * (R : ℝ) := by
          calc
            (K' : ℝ) * (R : ℝ) * (d - c) = ((K' : ℝ) * (d - c)) * (R : ℝ) := by ring
            _ ≤ (1 / 2) * (R : ℝ) := mul_le_mul_of_nonneg_right hstep R.coe_nonneg
        have hMR : (M₀ : ℝ) * (d - c) ≤ ((R : ℝ) - 1) / 2 := by
          simp only [R, δ, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, hδ]
          linarith
        simp only [L, NNReal.coe_add, NNReal.coe_mul]; linarith }
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma exists_ode_Icc_right_bisect {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} {K' : ℝ≥0}
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc a b ×ˢ Set.univ))
    (hv_lip : ∀ t ∈ Set.Icc a b, LipschitzWith K' (v t)) :
    ∀ (k : ℕ) {c d : ℝ}, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
      (K' : ℝ) * (d - c) ≤ (2 : ℝ) ^ k / 2 →
      ∀ y₀ : EuclideanSpace ℝ (Fin n),
        ∃ y : ℝ → EuclideanSpace ℝ (Fin n), y c = y₀ ∧
          ∀ t ∈ Set.Icc c d, HasDerivWithinAt y (v t (y t)) (Set.Icc c d) t
  | 0, c, d, hcd, hsub, hstep, y₀ =>
      exists_ode_Icc_small_step hcd hsub (by simpa using hstep) hv_cont hv_lip y₀
  | k + 1, c, d, hcd, hsub, hstep, y₀ => by
      let m : ℝ := (c + d) / 2
      have hcm : c ≤ m := by simp only [m]; linarith
      have hmd : m ≤ d := by simp only [m]; linarith
      have hstep₁ : (K' : ℝ) * (m - c) ≤ (2 : ℝ) ^ k / 2 := by
        rw [show m - c = (d - c) / 2 by simp only [m]; ring]; rw [pow_succ] at hstep; linarith
      have hstep₂ : (K' : ℝ) * (d - m) ≤ (2 : ℝ) ^ k / 2 := by
        rw [show d - m = (d - c) / 2 by simp only [m]; ring]; rw [pow_succ] at hstep; linarith
      obtain ⟨y₁, hy₁c, hy₁d⟩ := exists_ode_Icc_right_bisect hv_cont hv_lip k hcm
        ((Set.Icc_subset_Icc_right hmd).trans hsub) hstep₁ y₀
      obtain ⟨y₂, hy₂m, hy₂d⟩ := exists_ode_Icc_right_bisect hv_cont hv_lip k hmd
        ((Set.Icc_subset_Icc_left hcm).trans hsub) hstep₂ (y₁ m)
      exact ⟨fun t ↦ if t ≤ m then y₁ t else y₂ t, by simp [hcm, hy₁c],
        glue_hasDerivWithinAt_Icc hcm hmd hy₂m.symm hy₁d hy₂d⟩

private lemma exists_ode_Icc_of_lipschitzWith {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a b t₀ : ℝ} {K' : ℝ≥0} (ht₀ : t₀ ∈ Set.Icc a b)
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc a b ×ˢ Set.univ))
    (hv_lip : ∀ t ∈ Set.Icc a b, LipschitzWith K' (v t))
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin n), y t₀ = y₀ ∧
      ∀ t ∈ Set.Icc a b, HasDerivWithinAt y (v t (y t)) (Set.Icc a b) t := by
  obtain ⟨k₁, hk₁⟩ := pow_unbounded_of_one_lt (2 * ((K' : ℝ) * (b - t₀))) (one_lt_two (α := ℝ))
  obtain ⟨y_r, hy_rt₀, hy_rd⟩ := exists_ode_Icc_right_bisect hv_cont hv_lip k₁ ht₀.2
    (Set.Icc_subset_Icc_left ht₀.1) (by linarith) y₀
  let v_rev : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s z ↦ -v (-s) z
  have hv_rev_cont : ContinuousOn (Function.uncurry v_rev) (Set.Icc (-b) (-a) ×ˢ Set.univ) := by
    have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (-p.1, p.2)) :=
      continuous_fst.neg.prodMk continuous_snd
    exact (hv_cont.comp hmap.continuousOn fun p hp ↦ by
      have hp1 : p.1 ∈ Set.Icc (-b) (-a) := (Set.mem_prod.mp hp).1
      exact ⟨⟨by linarith [hp1.2], by linarith [hp1.1]⟩, trivial⟩).neg
  have hv_rev_lip : ∀ s ∈ Set.Icc (-b) (-a), LipschitzWith K' (v_rev s) := fun s hs ↦
    LipschitzWith.of_dist_le_mul fun u w ↦ by
      simpa [v_rev, dist_neg_neg] using
        (hv_lip (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).dist_le_mul u w
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt (2 * ((K' : ℝ) * ((-a) - (-t₀))))
    (one_lt_two (α := ℝ))
  obtain ⟨z, hzt₀, hzd⟩ := exists_ode_Icc_right_bisect hv_rev_cont hv_rev_lip k₂
    (neg_le_neg ht₀.1) (Set.Icc_subset_Icc_left (neg_le_neg ht₀.2)) (by linarith) y₀
  let y_l : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ z (-t)
  have hy_ld : ∀ t ∈ Set.Icc a t₀, HasDerivWithinAt y_l (v t (y_l t)) (Set.Icc a t₀) t :=
    fun t ht ↦ by
    have hcomp :
        HasDerivWithinAt (z ∘ Neg.neg) ((-1 : ℝ) • v_rev (-t) (z (-t))) (Set.Icc a t₀) t :=
      (hzd (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩).scomp t
        (hasDerivAt_neg t).hasDerivWithinAt fun s hs ↦ ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
    convert hcomp using 1
    · rfl
    · simp [v_rev, y_l]
  exact ⟨fun t ↦ if t ≤ t₀ then y_l t else y_r t, by simp [y_l, hzt₀],
    glue_hasDerivWithinAt_Icc ht₀.1 ht₀.2 (hzt₀.trans hy_rt₀.symm) hy_ld hy_rd⟩

private lemma exists_nhdsWithin_Icc_containing {I : Set ℝ} {t₀ t : ℝ}
    (hI : I.OrdConnected) (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hIn : I.Nontrivial) :
    ∃ a b : ℝ, a ≤ b ∧ Set.Icc a b ⊆ I ∧ t₀ ∈ Set.Icc a b ∧ t ∈ Set.Icc a b ∧
      Set.Icc a b ∈ 𝓝[I] t := by
  rcases ordConnected_nontrivial_dichotomy hIn (t := t) with
      ⟨r, hr, s, hs, hrt, hts⟩ | ⟨⟨s, hs, hts⟩, hsub_ici⟩ | ⟨⟨r, hr, hrt⟩, hsub_iic⟩
  · let a := min t₀ r; let b := max t₀ s
    have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
    have haI : a ∈ I := min_rec' (fun x ↦ x ∈ I) ht₀ hr
    have hbI : b ∈ I := max_rec' (fun x ↦ x ∈ I) ht₀ hs
    refine ⟨a, b, hab, (by simpa [Set.uIcc_of_le hab] using hI.uIcc_subset haI hbI),
      ⟨min_le_left _ _, le_max_left _ _⟩,
      ⟨(min_le_right _ _).trans hrt.le, hts.le.trans (le_max_right _ _)⟩,
      nhdsWithin_le_nhds (Filter.mem_of_superset (Icc_mem_nhds hrt hts)
        (Set.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))⟩
  · let a := min t₀ t; let b := max t₀ s
    have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
    have haI : a ∈ I := min_rec' (fun x ↦ x ∈ I) ht₀ ht
    have hbI : b ∈ I := max_rec' (fun x ↦ x ∈ I) ht₀ hs
    refine ⟨a, b, hab, (by simpa [Set.uIcc_of_le hab] using hI.uIcc_subset haI hbI),
      ⟨min_le_left _ _, le_max_left _ _⟩,
      ⟨min_le_right _ _, hts.le.trans (le_max_right _ _)⟩,
      Filter.mem_of_superset (Filter.inter_mem (s := I) (t := Set.Iic s) self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iic_mem_nhds hts)))
        fun u hu ↦ ⟨(min_le_right _ _).trans (hsub_ici hu.1), hu.2.trans (le_max_right _ _)⟩⟩
  · let a := min t₀ r; let b := max t₀ t
    have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
    have haI : a ∈ I := min_rec' (fun x ↦ x ∈ I) ht₀ hr
    have hbI : b ∈ I := max_rec' (fun x ↦ x ∈ I) ht₀ ht
    refine ⟨a, b, hab, (by simpa [Set.uIcc_of_le hab] using hI.uIcc_subset haI hbI),
      ⟨min_le_left _ _, le_max_left _ _⟩,
      ⟨(min_le_right _ _).trans hrt.le, le_max_right _ _⟩,
      Filter.mem_of_superset (Filter.inter_mem (s := I) (t := Set.Ici r) self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ici_mem_nhds hrt)))
        fun u hu ↦ ⟨(min_le_right _ _).trans hu.2, (hsub_iic hu.1).trans (le_max_right _ _)⟩⟩

/-- **Multi-order Picard–Lindelöf global existence and uniqueness theorem** (`Lemma 1`,
`\label{t:Picard}`, global part): if `F` is continuous on `I ×ˢ Set.univ` and uniformly
Lipschitz in `x` on every compact subinterval `Set.Icc a b ⊆ I`, and `T · (α j)` is continuous
and positive on `I` for `0 < α j ≤ 1`, then the multi-order initial value problem
`G_T^{α_j} x_j = F_j(t, x)`, `x(t₀) = x₀` has a unique global solution on `I`. -/
theorem existsUnique_multiOrderGenLocalIVP_global {n : ℕ} {T : ℝ → ℝ → ℝ} {α : Fin n → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {I : Set ℝ} {t₀ : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (hI : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (hα0 : ∀ j : Fin n, 0 < α j) (hα1 : ∀ j : Fin n, α j ≤ 1)
    (hTcont : ∀ j : Fin n, ContinuousOn (fun ω ↦ T ω (α j)) I)
    (hTpos : ∀ j : Fin n, ∀ ω ∈ I, 0 < T ω (α j))
    (hFcont : ContinuousOn (Function.uncurry F) (I ×ˢ Set.univ))
    (hFlip : ∀ a b : ℝ, Set.Icc a b ⊆ I → ∃ K : ℝ≥0, ∀ t ∈ Set.Icc a b, LipschitzWith K (F t)) :
    (∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsMultiOrderGenLocalSol T α F I x ∧ x t₀ = x₀) ∧
    ∀ x y : ℝ → EuclideanSpace ℝ (Fin n),
      IsMultiOrderGenLocalSol T α F I x → x t₀ = x₀ →
      IsMultiOrderGenLocalSol T α F I y → y t₀ = x₀ →
      Set.EqOn x y I := by
  classical
  have hIcc_sol : ∀ a b : ℝ, Set.Icc a b ⊆ I → t₀ ∈ Set.Icc a b →
      (∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        IsMultiOrderGenLocalSol T α F (Set.Icc a b) x ∧ x t₀ = x₀) ∧
      ∀ x y : ℝ → EuclideanSpace ℝ (Fin n),
        IsMultiOrderGenLocalSol T α F (Set.Icc a b) x → x t₀ = x₀ →
        IsMultiOrderGenLocalSol T α F (Set.Icc a b) y → y t₀ = x₀ →
        Set.EqOn x y (Set.Icc a b) := by
    intro a b hsub ht₀ab
    obtain ⟨K, hFK⟩ := hFlip a b hsub
    obtain ⟨K', hFtK'⟩ := scaledVectorField_lipschitzOnWith
      (fun j ↦ (hTcont j).mono hsub) (fun j ω hω ↦ hTpos j ω (hsub hω)) isCompact_Icc
      fun t ht ↦ (hFK t ht).lipschitzOnWith
    obtain ⟨x, hxt₀, hxd⟩ := exists_ode_Icc_of_lipschitzWith ht₀ab
      (scaledVectorField_continuousOn (fun j ↦ (hTcont j).mono hsub)
        (fun j ω hω ↦ hTpos j ω (hsub hω)) (hFcont.mono (Set.prod_mono hsub Set.Subset.rfl)))
      (fun t ht ↦ lipschitzOnWith_univ.mp (hFtK' t ht)) x₀
    refine ⟨⟨x, ?_, hxt₀⟩, fun x₁ y₁ hx₁ hx₁₀ hy₁ hy₁₀ ↦ ?_⟩
    · rw [isMultiOrderGenLocalSol_iff_hasDerivWithinAt hα0 hα1 fun j ω hω ↦ hTpos j ω (hsub hω)]
      exact hxd
    · rw [isMultiOrderGenLocalSol_iff_hasDerivWithinAt hα0 hα1
        fun j ω hω ↦ hTpos j ω (hsub hω)] at hx₁ hy₁
      exact eqOn_ode_Icc_of_lipschitzOnWith (s := Set.univ) (K' := K') ht₀ab.1 ht₀ab.2
        hFtK' (fun t ht ↦ ⟨hx₁ t ht, trivial⟩) (fun t ht ↦ ⟨hy₁ t ht, trivial⟩)
        (hx₁₀.trans hy₁₀.symm)
  have hunique : ∀ x y : ℝ → EuclideanSpace ℝ (Fin n),
      IsMultiOrderGenLocalSol T α F I x → x t₀ = x₀ →
      IsMultiOrderGenLocalSol T α F I y → y t₀ = x₀ →
      Set.EqOn x y I := by
    intro x y hx hx₀ hy hy₀ t ht
    have hsub : Set.Icc (min t₀ t) (max t₀ t) ⊆ I := by
      simpa [Set.uIcc] using hI.uIcc_subset ht₀ ht
    exact (hIcc_sol (min t₀ t) (max t₀ t) hsub ⟨min_le_left _ _, le_max_left _ _⟩).2 x y
      (fun s hs j ↦ (hx s (hsub hs) j).mono hsub) hx₀
      (fun s hs j ↦ (hy s (hsub hs) j).mono hsub) hy₀ ⟨min_le_right _ _, le_max_right _ _⟩
  have hex_uIcc : ∀ t : ℝ, t ∈ I → ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      IsMultiOrderGenLocalSol T α F (Set.uIcc t₀ t) x ∧ x t₀ = x₀ := fun t ht ↦ by
    simpa [Set.uIcc] using (hIcc_sol (min t₀ t) (max t₀ t) (hI.uIcc_subset ht₀ ht)
      ⟨min_le_left _ _, le_max_left _ _⟩).1
  let x_glob : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    if ht : t ∈ I then (hex_uIcc t ht).choose t else x₀
  have hx_glob_t₀ : x_glob t₀ = x₀ := by
    dsimp only [x_glob]; rw [dite_eq_left ht₀]; exact (hex_uIcc t₀ ht₀).choose_spec.2
  refine ⟨⟨x_glob, ?_, hx_glob_t₀⟩, hunique⟩
  by_cases hIn : I.Nontrivial
  · intro t ht j
    obtain ⟨a, b, _, hsub, ht₀ab, htab, hmem⟩ :=
      exists_nhdsWithin_Icc_containing hI ht₀ ht hIn
    obtain ⟨x_ab, hx_ab_sol, hx_ab_t₀⟩ := (hIcc_sol a b hsub ht₀ab).1
    have hagree : Set.EqOn x_glob x_ab (Set.Icc a b) := by
      intro s hs
      have hsI : s ∈ I := hsub hs
      dsimp only [x_glob]; rw [dite_eq_left hsI]
      have hu_sub : Set.Icc (min t₀ s) (max t₀ s) ⊆ Set.Icc a b := by
        simpa [Set.uIcc] using ordConnected_Icc.uIcc_subset ht₀ab hs
      have hx_u_sol : IsMultiOrderGenLocalSol T α F (Set.Icc (min t₀ s) (max t₀ s))
          (hex_uIcc s hsI).choose := by
        simpa [Set.uIcc] using (hex_uIcc s hsI).choose_spec.1
      exact ((hIcc_sol (min t₀ s) (max t₀ s) (hu_sub.trans hsub)
        ⟨min_le_left _ _, le_max_left _ _⟩).2
        (hex_uIcc s hsI).choose x_ab hx_u_sol (hex_uIcc s hsI).choose_spec.2
        (fun r hr k ↦ (hx_ab_sol r (hu_sub hr) k).mono hu_sub) hx_ab_t₀)
        ⟨min_le_right _ _, le_max_right _ _⟩
    have hderiv_ab : HasGenLocalDerivWithinAt T (α j) (fun s ↦ x_ab s j) I
        (F t (x_glob t) j) t := by
      rw [hagree htab]
      have hd_ord := (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real htab (hα0 j) (hα1 j)
        (hTpos j t ht)).mp (hx_ab_sol t htab j)
      exact (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht (hα0 j) (hα1 j)
        (hTpos j t ht)).mpr (hd_ord.mono_of_mem_nhdsWithin hmem)
    exact hderiv_ab.congr_of_eventuallyEq (by
      filter_upwards [hmem] with s hs; exact congrArg (fun v ↦ v j) (hagree hs).symm)
  · rw [Set.not_nontrivial_iff] at hIn
    have hI_eq : I = {t₀} :=
      Set.Subset.antisymm (fun s hs ↦ hIn hs ht₀) (Set.singleton_subset_iff.mpr ht₀)
    intro s hs j
    rw [hI_eq] at hs ⊢
    obtain rfl : t₀ = s := (Set.mem_singleton_iff.mp hs).symm
    rw [hasGenLocalDerivWithinAt_def, genLocalFilter_singleton_eq_bot (hα0 j) (hTpos j t₀ ht₀)]
    exact tendsto_bot

end Picard

end Papers.arxiv_2307_15755
