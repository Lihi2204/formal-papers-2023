module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.Primitives
public import Papers.arxiv_2301_10102.SingleSwitchingTester
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multilinear Extensions and Tal's All-Level Fourier $L_1$ Bound from Criticality

Formalizes half-point criticality (`IsCriticalAtHalf`, `IsHereditarilyCriticalAtHalf`), the
multilinear extension `multilinearExt` on `[-1, 1]^n` (boundedness and `L_1`-Lipschitzness),
decision-tree level-`k` Fourier `L_1` bounds (`dt_level_l1_fourier_bound`), and Tal's all-level
Fourier `L_1` bound (`criticalityAtHalf_level_l1_fourier_bound`).
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### Half-Point Criticality Predicates -/

/-- Half-point criticality predicate: `Pr_{ρ ~ R_{1/(2*lam)}}[dtDepth (f|_ρ) ≥ t] ≤ (1 / 2)^t`
for all `t : ℕ`. This single-point tail suffices for Tal's all-level Fourier `L_1` bound and the
polarized random-walk PRG. -/
@[expose] noncomputable def IsCriticalAtHalf {n : ℕ} (f : BoolFunc n) (lam : ℝ) : Prop :=
  ∀ t : ℕ, rpDtTail (1 / (2 * lam)) f t ≤ (1 / 2 : ℝ) ^ t

/-- Hereditary half-point criticality (`∀ ρ, IsCriticalAtHalf (restrictFunc f ρ) lam`). -/
@[expose] noncomputable def IsHereditarilyCriticalAtHalf {n : ℕ} (f : BoolFunc n)
    (lam : ℝ) : Prop :=
  ∀ ρ : Restriction n, IsCriticalAtHalf (restrictFunc f ρ) lam

/-- Full criticality `IsCritical f lam` (`1 ≤ lam`) implies half-point criticality. -/
theorem IsCritical.toAtHalf {n : ℕ} {f : BoolFunc n} {lam : ℝ}
    (hlam1 : 1 ≤ lam) (h : IsCritical f lam) : IsCriticalAtHalf f lam := by
  intro t
  have hp0 : (0 : ℝ) ≤ 1 / (2 * lam) := by positivity
  have hp1 : 1 / (2 * lam) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hmul : (1 / (2 * lam)) * lam = 1 / 2 := by
    field_simp [(by linarith : lam ≠ 0)]
  simpa only [hmul] using h (1 / (2 * lam)) hp0 hp1 t

/-- Hereditary full criticality implies hereditary half-point criticality. -/
theorem IsHereditarilyCritical.toAtHalf {n : ℕ} {f : BoolFunc n} {lam : ℝ}
    (hlam1 : 1 ≤ lam) (h : IsHereditarilyCritical f lam) :
    IsHereditarilyCriticalAtHalf f lam :=
  fun ρ => (h ρ).toAtHalf hlam1

/-! ### Multilinear Extension on `[-1, 1]^n` -/

/-- Multilinear extension `f̃(z) = ∑_S f̂(S) ∏_{i ∈ S} z_i` of `boolToSign ∘ f` to `ℝ^n`. -/
@[expose] noncomputable def multilinearExt {n : ℕ} (f : BoolFunc n) (z : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), fourierCoeff (boolToSign ∘ f) S * ∏ i ∈ S, z i

/-- Sum formula for `multilinearExt`. -/
theorem multilinearExt_eq_sum {n : ℕ} (f : BoolFunc n) (z : Fin n → ℝ) :
    multilinearExt f z =
      ∑ S : Finset (Fin n), fourierCoeff (boolToSign ∘ f) S * ∏ i ∈ S, z i := rfl

/-- Average restricted Fourier coefficient under `R_p` equals `p ^ |S| * f̂(S)`. -/
theorem rp_restricted_fourierCoeff_avg {n : ℕ} (p : ℝ) (f : BoolFunc n) (S : Finset (Fin n)) :
    (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
      rpWeight p ρ * fourierCoeff (boolToSign ∘ restrictFunc f ρ) S) =
    p ^ S.card * fourierCoeff (boolToSign ∘ f) S := by
  have hfc : ∀ ρ : Restriction n,
      fourierCoeff (boolToSign ∘ restrictFunc f ρ) S =
        (1 / (2 ^ n : ℝ)) * ∑ x : Assignment n, boolToSign (f (ρ.fill x)) * walshChar S x := by
    intro ρ
    rw [fourierCoeff_eq_cslib, Cslib.BitString.fourierCoeff_eq_sum, Fintype.card_fin,
      one_div_mul_eq_div]
    rfl
  simp_rw [hfc, ← mul_assoc, mul_comm (rpWeight p _) (1 / (2 ^ n : ℝ)), mul_assoc, ← Finset.mul_sum]
  have hrhs : p ^ S.card * fourierCoeff (boolToSign ∘ f) S =
      (1 / (2 ^ n : ℝ)) * (p ^ S.card * ∑ y : Assignment n, boolToSign (f y) * walshChar S y) := by
    rw [fourierCoeff_eq_cslib, Cslib.BitString.fourierCoeff_eq_sum, Fintype.card_fin]
    simp only [Function.comp_apply]
    ring
  rw [hrhs]
  congr 1
  simp_rw [Finset.mul_sum]
  have hinner :
      (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
        ∑ x : Assignment n, rpWeight p ρ * (boolToSign (f (ρ.fill x)) * walshChar S x)) =
      ∑ y : Assignment n, boolToSign (f y) *
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
          ∑ x ∈ Finset.univ.filter (fun x : Assignment n => ρ.fill x = y),
            rpWeight p ρ * walshChar S x := by
    rw [Finset.sum_comm]
    have hsplit : ∀ x : Assignment n,
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
          rpWeight p ρ * (boolToSign (f (ρ.fill x)) * walshChar S x)) =
        ∑ y : Assignment n,
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free ∧ ρ.fill x = y),
            rpWeight p ρ * (boolToSign (f y) * walshChar S x) := by
      intro x
      have hfib := (Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free))
        (t := (Finset.univ : Finset (Assignment n)))
        (g := fun ρ : Restriction n => ρ.fill x) (fun _ _ => Finset.mem_univ _)
        (fun ρ => rpWeight p ρ * (boolToSign (f (ρ.fill x)) * walshChar S x))).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hfeq : (Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free)).filter
            (fun ρ => ρ.fill x = y) =
          Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free ∧ ρ.fill x = y) := by
        ext ρ; simp
      rw [hfeq]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [(Finset.mem_filter.mp hρ).2.2]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    have hswap :
        (∑ x : Assignment n,
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free ∧ ρ.fill x = y),
            rpWeight p ρ * (boolToSign (f y) * walshChar S x)) =
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
          ∑ x ∈ Finset.univ.filter (fun x : Assignment n => ρ.fill x = y),
            boolToSign (f y) * (rpWeight p ρ * walshChar S x) := by
      have h1 : ∀ x : Assignment n,
          (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free ∧ ρ.fill x = y),
            rpWeight p ρ * (boolToSign (f y) * walshChar S x)) =
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
            if ρ.fill x = y then boolToSign (f y) * (rpWeight p ρ * walshChar S x) else 0 := by
        intro x
        rw [← Finset.sum_filter]
        have hfeq : (Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free)).filter
              (fun ρ => ρ.fill x = y) =
            Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free ∧ ρ.fill x = y) := by
          ext ρ; simp
        rw [hfeq]
        refine Finset.sum_congr rfl fun ρ _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_filter]
    rw [hswap]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
  rw [hinner]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hweight_y :
      (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
        ∑ x ∈ Finset.univ.filter (fun x : Assignment n => ρ.fill x = y),
          rpWeight p ρ * walshChar S x) =
      p ^ S.card * walshChar S y := by
    have hchi_eq : ∀ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
        ∀ x ∈ Finset.univ.filter (fun x : Assignment n => ρ.fill x = y),
          walshChar S x = walshChar S y := by
      intro ρ hρ x hx
      have hSfree : S ⊆ ρ.free := (Finset.mem_filter.mp hρ).2
      have hfill : ρ.fill x = y := (Finset.mem_filter.mp hx).2
      rw [walshChar_eq_chi, walshChar_eq_chi, Cslib.BitString.chi_eq_prod_signVal,
        Cslib.BitString.chi_eq_prod_signVal]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hfree_i : ρ i = none := Cslib.BitString.PartialAssignment.mem_free.mp (hSfree hi)
      have hxi : x i = y i := by
        rw [← hfill, Cslib.BitString.PartialAssignment.fill_of_eq_none hfree_i]
      rw [hxi]
    have hstep1 :
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
          ∑ x ∈ Finset.univ.filter (fun x : Assignment n => ρ.fill x = y),
            rpWeight p ρ * walshChar S x) =
        walshChar S y *
          ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
            ∑ x ∈ Finset.univ.filter (fun x : Assignment n => ρ.fill x = y),
              rpWeight p ρ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hchi_eq ρ hρ x hx, mul_comm]
    rw [hstep1, mul_comm]
    congr 1
    let wcoord (i : Fin n) (ox : Option Bool × Bool) : ℝ :=
      if (i ∈ S → ox.1 = none) ∧ (match ox.1 with | none => ox.2 | some b => b) = y i then
        rpCoordWeight p ox.1
      else 0
    have hprod_eq :
        (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
          ∑ x ∈ Finset.univ.filter (fun x : Assignment n => ρ.fill x = y),
            rpWeight p ρ) =
        ∑ f : Fin n → Option Bool × Bool, ∏ i : Fin n, wcoord i (f i) := by
      let e : (Fin n → Option Bool × Bool) ≃ Restriction n × Assignment n :=
        Equiv.arrowProdEquivProdArrow _ _ _
      have hfilt_sum :
          (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
            ∑ x ∈ Finset.univ.filter (fun x : Assignment n => ρ.fill x = y),
              rpWeight p ρ) =
          ∑ ρ : Restriction n, ∑ x : Assignment n,
            if S ⊆ ρ.free ∧ ρ.fill x = y then rpWeight p ρ else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        by_cases hS : S ⊆ ρ.free
        · simp only [hS, ↓reduceIte, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by simp only [true_and]
        · simp only [hS, ↓reduceIte]
          symm
          exact Finset.sum_eq_zero fun x _ => by simp only [false_and, ↓reduceIte]
      rw [hfilt_sum, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun x _ => ?_
      have hcond : (S ⊆ ρ.free ∧ ρ.fill x = y) ↔
          ∀ i : Fin n,
            (i ∈ S → ρ i = none) ∧
              (match ρ i with | none => x i | some b => b) = y i := by
        simp only [Finset.subset_iff, Cslib.BitString.PartialAssignment.mem_free, funext_iff,
          Cslib.BitString.PartialAssignment.fill]
        constructor
        · rintro ⟨h1, h2⟩ i
          refine ⟨fun hi => h1 hi, ?_⟩
          have h2i := h2 i
          cases hρi : ρ i <;> simpa [hρi] using h2i
        · intro h
          refine ⟨fun i hi => (h i).1 hi, fun i => ?_⟩
          have hi := (h i).2
          cases hρi : ρ i <;> simpa [hρi] using hi
      by_cases hc : S ⊆ ρ.free ∧ ρ.fill x = y
      · simp only [hc.1, hc.2, and_self, ↓reduceIte]
        have hall := hcond.mp hc
        rw [rpWeight_eq_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi := hall i
        dsimp only [wcoord, e]
        split_ifs with h
        · rfl
        · exact absurd hi h
      · simp only [hc, ↓reduceIte]
        have hnot : ¬∀ i : Fin n,
            (i ∈ S → ρ i = none) ∧
              (match ρ i with | none => x i | some b => b) = y i :=
          fun h => hc (hcond.mpr h)
        push Not at hnot
        rcases hnot with ⟨i₀, hi₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hfalse : ¬((i₀ ∈ S → ρ i₀ = none) ∧
            (match ρ i₀ with | none => x i₀ | some b => b) = y i₀) := by
          intro h
          exact hi₀ h.1 h.2
        simp [wcoord, e, hfalse]
    rw [hprod_eq, (Fintype.prod_sum wcoord).symm]
    have hcoord_sum : ∀ i : Fin n, (∑ ox : Option Bool × Bool, wcoord i ox) =
        if i ∈ S then p else 1 := by
      intro i
      rw [Fintype.sum_prod_type]
      have ho : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
        ext o; cases o with | none => simp | some b => cases b <;> simp
      have hb : (Finset.univ : Finset Bool) = {false, true} := by
        ext b; cases b <;> simp
      have ho1 : (none : Option Bool) ∉ ({some false, some true} : Finset (Option Bool)) := by
        decide
      have ho2 : (some false : Option Bool) ∉ ({some true} : Finset (Option Bool)) := by decide
      have hb1 : false ∉ ({true} : Finset Bool) := by decide
      rw [ho, Finset.sum_insert ho1, Finset.sum_insert ho2, Finset.sum_singleton]
      simp_rw [hb, Finset.sum_insert hb1, Finset.sum_singleton]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        cases hy : y i <;> simp [wcoord, hi, hy]
      · simp only [hi, ↓reduceIte]
        cases hy : y i <;> simp [wcoord, hi, hy]
    simp_rw [hcoord_sum, ← Finset.prod_filter]
    have hfeq : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
    rw [hfeq, Finset.prod_const]
  rw [hweight_y]
  ring

/-- On Boolean corners `z_i = boolToSign (x i)`, `multilinearExt f z = boolToSign (f x)`. -/
theorem multilinearExt_boolToSign {n : ℕ} (f : BoolFunc n) (x : Assignment n) :
    multilinearExt f (fun i => boolToSign (x i)) = boolToSign (f x) := by
  unfold multilinearExt
  have hprod : ∀ S : Finset (Fin n),
      (∏ i ∈ S, boolToSign (x i)) = Cslib.BitString.chi ℝ S x :=
    fun S => (Cslib.BitString.chi_eq_prod_signVal S x).symm
  simp_rw [hprod]
  exact Cslib.BitString.sum_fourierCoeff_mul_chi (boolToSign ∘ f) x

/-- At the origin `0`, `multilinearExt f 0 = fourierCoeff (boolToSign ∘ f) ∅`. -/
theorem multilinearExt_zero {n : ℕ} (f : BoolFunc n) :
    multilinearExt f (fun _ => 0) = fourierCoeff (boolToSign ∘ f) ∅ := by
  unfold multilinearExt
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      insert ∅ (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
      Finset.nonempty_iff_ne_empty, true_and, true_iff]
    exact em (S = ∅)
  rw [hpart, Finset.sum_insert (by simp), Finset.prod_empty, mul_one]
  have hz : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
      fourierCoeff (boolToSign ∘ f) S * ∏ _i ∈ S, (0 : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    rcases (Finset.mem_filter.mp hS).2 with ⟨i₀, hi₀⟩
    rw [Finset.prod_eq_zero hi₀ rfl, mul_zero]
  rw [hz, add_zero]

/-- Product-distribution probability mass on `Assignment n` with coordinate expectations `z`. -/
@[expose] noncomputable def prodBiasWeight {n : ℕ} (z : Fin n → ℝ) (x : Assignment n) : ℝ :=
  ∏ i : Fin n, ((1 + z i * boolToSign (x i)) / 2)

/-- `prodBiasWeight z` is a valid probability distribution whenever `z ∈ [-1, 1]^n`. -/
theorem prodBiasWeight_isProbDist {n : ℕ} {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, |z i| ≤ 1) :
    IsProbDist (prodBiasWeight z) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold prodBiasWeight
    refine Finset.prod_nonneg fun i _ => ?_
    have hi := abs_le.mp (hz i)
    cases x i <;> simp [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false] <;> linarith
  · unfold prodBiasWeight
    rw [(Fintype.prod_sum fun (i : Fin n) (b : Bool) => (1 + z i * boolToSign b) / 2).symm]
    refine Finset.prod_eq_one fun i _ => ?_
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false]
    ring

/-- Expectation of `walshChar S` under `prodBiasWeight z` is `∏_{i ∈ S} z_i`. -/
theorem sum_prodBiasWeight_walshChar {n : ℕ} (z : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ x : Assignment n, prodBiasWeight z x * walshChar S x) = ∏ i ∈ S, z i := by
  let g (i : Fin n) (b : Bool) : ℝ :=
    ((1 + z i * boolToSign b) / 2) * (if i ∈ S then boolToSign b else 1)
  have hpt : ∀ x : Assignment n,
      prodBiasWeight z x * walshChar S x = ∏ i : Fin n, g i (x i) := by
    intro x
    unfold prodBiasWeight
    rw [walshChar_eq_chi, Cslib.BitString.chi_eq_prod_signVal]
    have hw : (∏ i ∈ S, boolToSign (x i)) =
        ∏ i : Fin n, (if i ∈ S then boolToSign (x i) else 1) := by
      rw [← Finset.prod_filter]
      congr 1
      ext i
      simp
    rw [hw, ← Finset.prod_mul_distrib]
  simp_rw [hpt]
  rw [(Fintype.prod_sum g).symm]
  have hcoord : ∀ i : Fin n, (∑ b : Bool, g i b) = if i ∈ S then z i else 1 := by
    intro i
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_singleton]
    by_cases hi : i ∈ S <;>
      simp [g, hi, Cslib.BitString.signVal_true, Cslib.BitString.signVal_false] <;> ring
  simp_rw [hcoord]
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp

/-- Product-distribution expectation identity for `multilinearExt`. -/
theorem multilinearExt_eq_prodBias_exp {n : ℕ} (f : BoolFunc n) (z : Fin n → ℝ) :
    multilinearExt f z = ∑ x : Assignment n, prodBiasWeight z x * boolToSign (f x) := by
  have hinv : ∀ x : Assignment n,
      prodBiasWeight z x * boolToSign (f x) =
        ∑ S : Finset (Fin n),
          fourierCoeff (boolToSign ∘ f) S * (prodBiasWeight z x * walshChar S x) := by
    intro x
    conv_lhs =>
      rw [show boolToSign (f x) = (boolToSign ∘ f) x from rfl,
        ← Cslib.BitString.sum_fourierCoeff_mul_chi (boolToSign ∘ f) x]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by
      ring
  simp_rw [hinv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, sum_prodBiasWeight_walshChar]

/-- Boundedness `|multilinearExt f z| ≤ 1` for all `z ∈ [-1, 1]^n`. -/
theorem abs_multilinearExt_le_one {n : ℕ} (f : BoolFunc n) {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, |z i| ≤ 1) :
    |multilinearExt f z| ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := prodBiasWeight_isProbDist hz
  rw [multilinearExt_eq_prodBias_exp]
  calc
    |∑ x : Assignment n, prodBiasWeight z x * boolToSign (f x)|
      ≤ ∑ x : Assignment n, |prodBiasWeight z x * boolToSign (f x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Assignment n, prodBiasWeight z x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hnn x)]
        cases f x <;> norm_num [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false]
    _ = 1 := hsum

/-- Single-coordinate Lipschitz bound for `multilinearExt f` on `[-1, 1]^n`. -/
theorem abs_multilinearExt_update_sub {n : ℕ} (f : BoolFunc n) {z : Fin n → ℝ}
    (hz : ∀ j : Fin n, |z j| ≤ 1) (i : Fin n) (a b : ℝ) :
    |multilinearExt f (Function.update z i a) - multilinearExt f (Function.update z i b)| ≤
      |a - b| := by
  let C₀ : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
    fourierCoeff (boolToSign ∘ f) S * ∏ j ∈ S, z j
  let C₁ : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
    fourierCoeff (boolToSign ∘ f) S * ∏ j ∈ S.erase i, z j
  have hlin : ∀ t : ℝ, multilinearExt f (Function.update z i t) = C₀ + t * C₁ := by
    intro t
    unfold multilinearExt
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∈ S)]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hni : i ∉ S := (Finset.mem_filter.mp hS).2
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hni (h ▸ hj)
      simp [hji]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
      rw [← Finset.mul_prod_erase S _ hiS, Function.update_self]
      have hrest : (∏ j ∈ S.erase i, Function.update z i t j) = ∏ j ∈ S.erase i, z j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [Finset.ne_of_mem_erase hj]
      rw [hrest]
      ring
  have hpos1 : |C₀ + 1 * C₁| ≤ 1 := by
    rw [← hlin 1]
    refine abs_multilinearExt_le_one f fun j => ?_
    by_cases hji : j = i
    · subst hji; norm_num
    · simpa [hji] using hz j
  have hneg1 : |C₀ + (-1) * C₁| ≤ 1 := by
    rw [← hlin (-1)]
    refine abs_multilinearExt_le_one f fun j => ?_
    by_cases hji : j = i
    · subst hji; norm_num
    · simpa [hji] using hz j
  have hC1 : |C₁| ≤ 1 := by
    have h2 : |2 * C₁| ≤ 2 := by
      have heq : 2 * C₁ = (C₀ + 1 * C₁) - (C₀ + (-1) * C₁) := by ring
      rw [heq]
      exact le_trans (abs_sub _ _) (by linarith)
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h2
    linarith
  rw [hlin a, hlin b, show (C₀ + a * C₁) - (C₀ + b * C₁) = (a - b) * C₁ by ring, abs_mul]
  exact le_trans (mul_le_mul_of_nonneg_left hC1 (abs_nonneg _)) (by rw [mul_one])

/-- `L_1`-Lipschitz continuity of `multilinearExt f` on the cube `[-1, 1]^n`. -/
theorem abs_multilinearExt_sub_le_sum {n : ℕ} (f : BoolFunc n) {u v : Fin n → ℝ}
    (hu : ∀ i : Fin n, |u i| ≤ 1) (hv : ∀ i : Fin n, |v i| ≤ 1) :
    |multilinearExt f u - multilinearExt f v| ≤ ∑ i : Fin n, |u i - v i| := by
  let w (k : ℕ) : Fin n → ℝ := fun j => if j.val < k then v j else u j
  have hw_bound : ∀ (k : ℕ) (j : Fin n), |w k j| ≤ 1 := by
    intro k j
    dsimp only [w]
    split_ifs
    · exact hv j
    · exact hu j
  have hstep : ∀ k : ℕ, k ≤ n →
      |multilinearExt f (w 0) - multilinearExt f (w k)| ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), |u j - v j| := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hkn
      have hk_lt : k < n := hkn
      let idx : Fin n := ⟨k, hk_lt⟩
      have hw_upd : w (k + 1) = Function.update (w k) idx (v idx) := by
        funext j
        dsimp only [w, idx]
        by_cases hjk : j.val = k
        · have hj_eq : j = ⟨k, hk_lt⟩ := Fin.ext hjk
          subst hj_eq
          simp
        · have hj_ne : j ≠ ⟨k, hk_lt⟩ := fun h => hjk (congrArg Fin.val h)
          rw [Function.update_of_ne hj_ne]
          by_cases hlt : j.val < k
          · have hlt1 : j.val < k + 1 := by omega
            simp [hlt, hlt1]
          · have hlt1 : ¬(j.val < k + 1) := by omega
            simp [hlt, hlt1]
      have hw_k_idx : w k idx = u idx := by simp [w, idx]
      have htri := abs_sub_le (multilinearExt f (w 0)) (multilinearExt f (w k))
        (multilinearExt f (w (k + 1)))
      have hprev := ih (by omega)
      have hcur : |multilinearExt f (w k) - multilinearExt f (w (k + 1))| ≤ |u idx - v idx| := by
        have hself : w k = Function.update (w k) idx (u idx) := by
          rw [← hw_k_idx, Function.update_eq_self]
        conv_lhs => rw [hself, hw_upd]
        exact abs_multilinearExt_update_sub f (hw_bound k) idx (u idx) (v idx)
      have hfilt : Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
          insert idx (Finset.univ.filter (fun j : Fin n => j.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, idx]
        constructor
        · intro h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | heq
          · exact Or.inr h1
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | h1)
          · exact Nat.lt_succ_self k
          · omega
      have hnot : idx ∉ Finset.univ.filter (fun j : Fin n => j.val < k) := by simp [idx]
      rw [hfilt, Finset.sum_insert hnot]
      linarith
  have hw0 : w 0 = u := by funext j; simp [w]
  have hwn : w n = v := by funext j; simp [w, j.isLt]
  have hfiltn : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
    ext j; simp
  have h := hstep n le_rfl
  rwa [hw0, hwn, hfiltn] at h

/-! ### Tal's (2017) All-Level Fourier `L_1` Bound from Criticality -/

/-- Prune repeated queries to coordinate `i` inside a `DecisionTree n` by fixing `x_i = val`. -/
@[expose] def dtFixVar {n : ℕ} (i : Fin n) (val : Bool) : DecisionTree n → DecisionTree n
  | .leaf b => .leaf b
  | .node j lo hi =>
    if j = i then
      if val then dtFixVar i val hi else dtFixVar i val lo
    else
      .node j (dtFixVar i val lo) (dtFixVar i val hi)

/-- Fixing a variable in a decision tree does not increase its depth. -/
theorem dtFixVar_depth_le {n : ℕ} (i : Fin n) (val : Bool) (T : DecisionTree n) :
    (dtFixVar i val T).depth ≤ T.depth := by
  induction T with
  | leaf _ => exact le_rfl
  | node j lo hi ihlo ihhi =>
    simp only [dtFixVar, Cslib.DecisionTree.depth_node]
    split_ifs
    · omega
    · omega
    · simp only [Cslib.DecisionTree.depth_node]; omega

/-- `dtFixVar i val T` agrees with `T` whenever `x i = val`. -/
theorem dtFixVar_eval_of_eq {n : ℕ} (i : Fin n) (val : Bool) (T : DecisionTree n)
    {x : Assignment n} (hx : x i = val) :
    (dtFixVar i val T).eval x = T.eval x := by
  induction T with
  | leaf _ => rfl
  | node j lo hi ihlo ihhi =>
    simp only [dtFixVar, Cslib.DecisionTree.eval_node]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, hx]
      cases val
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
        exact ihlo
      · simp only [↓reduceIte, Bool.cond_true]
        exact ihhi
    · simp only [hji, ↓reduceIte, Cslib.DecisionTree.eval_node]
      cases x j
      · simp only [Bool.cond_false]; exact ihlo
      · simp only [Bool.cond_true]; exact ihhi

/-- `dtFixVar i val T` is invariant under flipping bit `i`. -/
theorem dtFixVar_eval_flipBit {n : ℕ} (i : Fin n) (val : Bool) (T : DecisionTree n)
    (x : Assignment n) :
    (dtFixVar i val T).eval (flipBit x i) = (dtFixVar i val T).eval x := by
  induction T with
  | leaf _ => rfl
  | node j lo hi ihlo ihhi =>
    simp only [dtFixVar]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
      cases val
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihlo
      · simp only [↓reduceIte]; exact ihhi
    · simp only [hji, ↓reduceIte, Cslib.DecisionTree.eval_node, flipBit_ne x hji]
      cases x j
      · simp only [Bool.cond_false]; exact ihlo
      · simp only [Bool.cond_true]; exact ihhi

/-- A function invariant under flipping bit `i` has zero Fourier coefficient on any `S ∋ i`. -/
theorem fourierCoeff_eq_zero_of_flipBit_inv {n : ℕ} {g : Assignment n → ℝ} {i : Fin n}
    (hinv : ∀ x : Assignment n, g (flipBit x i) = g x) {S : Finset (Fin n)} (hiS : i ∈ S) :
    fourierCoeff g S = 0 := by
  rw [fourierCoeff_eq_cslib, Cslib.BitString.fourierCoeff_eq_sum]
  let e : Assignment n ≃ Assignment n :=
    { toFun := fun x => flipBit x i
      invFun := fun x => flipBit x i
      left_inv := fun x => flipBit_involutive x i
      right_inv := fun x => flipBit_involutive x i }
  have hbij : (∑ x : Assignment n, g (e x) * walshChar S (e x)) =
      ∑ x : Assignment n, g x * walshChar S x :=
    Equiv.sum_comp e (fun x => g x * walshChar S x)
  have hneg : (∑ x : Assignment n, g (e x) * walshChar S (e x)) =
      -∑ x : Assignment n, g x * walshChar S x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change g (flipBit x i) * walshChar S (flipBit x i) = -(g x * walshChar S x)
    rw [hinv x, walshChar_flipBit]
    simp only [hiS, ↓reduceIte]
    ring
  have hzero : (∑ x : Assignment n, g x * walshChar S x) = 0 := by linarith
  change (∑ x : Assignment n, g x * walshChar S x) / 2 ^ Fintype.card (Fin n) = 0
  rw [hzero, zero_div]

/-- Level-`k` Fourier `L_1` mass of any depth-`≤ M` `DecisionTree n` is at most `Nat.choose M k`. -/
theorem dt_level_l1_fourier_bound_aux {n : ℕ} :
    ∀ (M : ℕ) (T : DecisionTree n), T.depth ≤ M →
      ∀ k : ℕ,
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          |fourierCoeff (boolToSign ∘ T.eval) S|) ≤ (Nat.choose M k : ℝ) := by
  intro M
  induction M with
  | zero =>
    intro T hT0 k
    cases T with
    | node j lo hi =>
      simp only [Cslib.DecisionTree.depth_node] at hT0
      omega
    | leaf b =>
      cases k with
      | zero =>
        rw [Finset.powersetCard_zero, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one]
        have hfc : fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.leaf b : DecisionTree n).eval) ∅ =
            boolToSign b := by
          have hfn : (boolToSign ∘ (Cslib.DecisionTree.leaf b : DecisionTree n).eval) =
              fun _ => boolToSign b := rfl
          rw [hfn, fourierCoeff_eq_cslib, Cslib.BitString.fourierCoeff_const]
          simp
        rw [hfc]
        cases b <;> norm_num [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false]
      | succ k' =>
        have hz : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k' + 1),
            |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.leaf b : DecisionTree n).eval) S| =
              0 := by
          intro S hS
          have hcard : S.card = k' + 1 := (Finset.mem_powersetCard.mp hS).2
          have hne : S ≠ ∅ := by
            intro h
            rw [h, Finset.card_empty] at hcard
            omega
          have hfn : (boolToSign ∘ (Cslib.DecisionTree.leaf b : DecisionTree n).eval) =
              fun _ => boolToSign b := rfl
          rw [hfn, fourierCoeff_eq_cslib, Cslib.BitString.fourierCoeff_const]
          simp [hne]
        rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]
        positivity
  | succ M ih =>
    intro T hTM k
    cases k with
    | zero =>
      rw [Finset.powersetCard_zero, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
        ← multilinearExt_zero]
      exact abs_multilinearExt_le_one T.eval (fun _ => by norm_num)
    | succ k' =>
      cases T with
      | leaf b =>
        have hz : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k' + 1),
            |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.leaf b : DecisionTree n).eval) S| =
              0 := by
          intro S hS
          have hcard : S.card = k' + 1 := (Finset.mem_powersetCard.mp hS).2
          have hne : S ≠ ∅ := by
            intro h
            rw [h, Finset.card_empty] at hcard
            omega
          have hfn : (boolToSign ∘ (Cslib.DecisionTree.leaf b : DecisionTree n).eval) =
              fun _ => boolToSign b := rfl
          rw [hfn, fourierCoeff_eq_cslib, Cslib.BitString.fourierCoeff_const]
          simp [hne]
        rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]
        positivity
      | node i lo hi =>
        simp only [Cslib.DecisionTree.depth_node] at hTM
        let lo₀ := dtFixVar i false lo
        let hi₁ := dtFixVar i true hi
        have hlo₀_d : lo₀.depth ≤ M := le_trans (dtFixVar_depth_le i false lo) (by omega)
        have hhi₁_d : hi₁.depth ≤ M := le_trans (dtFixVar_depth_le i true hi) (by omega)
        have heval_eq :
            (Cslib.DecisionTree.node i lo hi).eval =
              (Cslib.DecisionTree.node i lo₀ hi₁).eval := by
          funext x
          simp only [Cslib.DecisionTree.eval_node]
          cases hxi : x i
          · simp only [Bool.cond_false]
            exact (dtFixVar_eval_of_eq i false lo hxi).symm
          · simp only [Bool.cond_true]
            exact (dtFixVar_eval_of_eq i true hi hxi).symm
        rw [heval_eq]
        have hexp : ∀ S : Finset (Fin n),
            fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.node i lo₀ hi₁).eval) S =
              (1 / 2 : ℝ) * (fourierCoeff (boolToSign ∘ lo₀.eval) S +
                fourierCoeff (boolToSign ∘ hi₁.eval) S +
                fourierCoeff (boolToSign ∘ lo₀.eval) (symmDiff ({i} : Finset (Fin n)) S) -
                fourierCoeff (boolToSign ∘ hi₁.eval) (symmDiff ({i} : Finset (Fin n)) S)) := by
          intro S
          have hpt : ∀ x : Assignment n,
              (boolToSign ((Cslib.DecisionTree.node i lo₀ hi₁).eval x)) * walshChar S x =
                (1 / 2 : ℝ) * (boolToSign (lo₀.eval x) * walshChar S x +
                  boolToSign (hi₁.eval x) * walshChar S x +
                  boolToSign (lo₀.eval x) * walshChar (symmDiff ({i} : Finset (Fin n)) S) x -
                  boolToSign (hi₁.eval x) * walshChar (symmDiff ({i} : Finset (Fin n)) S) x) := by
            intro x
            simp_rw [walshChar_eq_chi]
            rw [← Cslib.BitString.chi_mul_chi ({i} : Finset (Fin n)) S x,
              Cslib.BitString.chi_singleton]
            simp only [Cslib.DecisionTree.eval_node]
            cases x i <;>
              simp [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false] <;> ring
          simp only [Cslib.BitString.fourierCoeff_eq_sum, Function.comp_apply]
          change (∑ x : Assignment n,
              boolToSign ((Cslib.DecisionTree.node i lo₀ hi₁).eval x) * walshChar S x) /
              2 ^ Fintype.card (Fin n) = _
          simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          ring
        have hlo_inv : ∀ x : Assignment n, (boolToSign ∘ lo₀.eval) (flipBit x i) =
            (boolToSign ∘ lo₀.eval) x :=
          fun x => congrArg boolToSign (dtFixVar_eval_flipBit i false lo x)
        have hhi_inv : ∀ x : Assignment n, (boolToSign ∘ hi₁.eval) (flipBit x i) =
            (boolToSign ∘ hi₁.eval) x :=
          fun x => congrArg boolToSign (dtFixVar_eval_flipBit i true hi x)
        let P_all := (Finset.univ : Finset (Fin n)).powersetCard (k' + 1)
        rw [← Finset.sum_filter_add_sum_filter_not P_all (fun S : Finset (Fin n) => i ∈ S)]
        have hsum_in :
            (∑ S ∈ P_all.filter (fun S => i ∈ S),
                |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.node i lo₀ hi₁).eval) S|) ≤
              (Nat.choose M k' : ℝ) := by
          have hterm_in : ∀ S ∈ P_all.filter (fun S => i ∈ S),
              |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.node i lo₀ hi₁).eval) S| ≤
                (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo₀.eval) (S.erase i)| +
                (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi₁.eval) (S.erase i)| := by
            intro S hS
            have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
            have hsd : symmDiff ({i} : Finset (Fin n)) S = S.erase i := by
              ext j
              simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
              constructor
              · rintro (⟨rfl, hjS⟩ | ⟨hjS, hji⟩)
                · exact absurd hiS hjS
                · exact ⟨hji, hjS⟩
              · rintro ⟨hji, hjS⟩
                exact Or.inr ⟨hjS, hji⟩
            rw [hexp S, fourierCoeff_eq_zero_of_flipBit_inv hlo_inv hiS,
              fourierCoeff_eq_zero_of_flipBit_inv hhi_inv hiS, hsd]
            set c := fourierCoeff (boolToSign ∘ lo₀.eval) (S.erase i)
            set d := fourierCoeff (boolToSign ∘ hi₁.eval) (S.erase i)
            rw [show (0 : ℝ) + 0 + c - d = c - d by ring, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            have h3 := abs_sub c d
            linarith
          let Q_base := ((Finset.univ : Finset (Fin n)).powersetCard k').filter (fun U => i ∉ U)
          have himg : P_all.filter (fun S => i ∈ S) = Q_base.image (insert i) := by
            ext S
            simp only [Finset.mem_filter, P_all, Q_base, Finset.mem_powersetCard,
              Finset.subset_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨hcard, hiS⟩
              refine ⟨S.erase i, ⟨?_, Finset.notMem_erase i S⟩, Finset.insert_erase hiS⟩
              rw [Finset.card_erase_of_mem hiS, hcard]
              rfl
            · rintro ⟨U, ⟨hUcard, hiU⟩, rfl⟩
              exact ⟨by rw [Finset.card_insert_of_notMem hiU, hUcard], Finset.mem_insert_self i U⟩
          have hinj : Set.InjOn (insert i) (Q_base : Set (Finset (Fin n))) := by
            intro U₁ hU₁ U₂ hU₂ heq
            have h1 : i ∉ U₁ := (Finset.mem_filter.mp hU₁).2
            have h2 : i ∉ U₂ := (Finset.mem_filter.mp hU₂).2
            have he := congrArg (fun S => S.erase i) heq
            rwa [Finset.erase_insert h1, Finset.erase_insert h2] at he
          calc
            (∑ S ∈ P_all.filter (fun S => i ∈ S),
                |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.node i lo₀ hi₁).eval) S|)
              ≤ ∑ S ∈ P_all.filter (fun S => i ∈ S),
                  ((1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo₀.eval) (S.erase i)| +
                   (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi₁.eval) (S.erase i)|) :=
                Finset.sum_le_sum hterm_in
            _ = ∑ U ∈ Q_base,
                  ((1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo₀.eval) U| +
                   (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi₁.eval) U|) := by
                rw [himg, Finset.sum_image hinj]
                refine Finset.sum_congr rfl fun U hU => ?_
                rw [Finset.erase_insert (Finset.mem_filter.mp hU).2]
            _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k',
                  ((1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo₀.eval) U| +
                   (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi₁.eval) U|) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity)
            _ = (1 / 2 : ℝ) *
                  (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k',
                    |fourierCoeff (boolToSign ∘ lo₀.eval) U|) +
                (1 / 2 : ℝ) *
                  (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k',
                    |fourierCoeff (boolToSign ∘ hi₁.eval) U|) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ (1 / 2 : ℝ) * (Nat.choose M k' : ℝ) + (1 / 2 : ℝ) * (Nat.choose M k' : ℝ) :=
                add_le_add (mul_le_mul_of_nonneg_left (ih lo₀ hlo₀_d k') (by norm_num))
                  (mul_le_mul_of_nonneg_left (ih hi₁ hhi₁_d k') (by norm_num))
            _ = (Nat.choose M k' : ℝ) := by ring
        have hsum_out :
            (∑ S ∈ P_all.filter (fun S => ¬i ∈ S),
                |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.node i lo₀ hi₁).eval) S|) ≤
              (Nat.choose M (k' + 1) : ℝ) := by
          have hterm_out : ∀ S ∈ P_all.filter (fun S => ¬i ∈ S),
              |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.node i lo₀ hi₁).eval) S| ≤
                (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo₀.eval) S| +
                (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi₁.eval) S| := by
            intro S hS
            have hniS : i ∉ S := (Finset.mem_filter.mp hS).2
            have hi_sd : i ∈ symmDiff ({i} : Finset (Fin n)) S := by
              rw [Finset.mem_symmDiff]
              exact Or.inl ⟨Finset.mem_singleton_self i, hniS⟩
            rw [hexp S, fourierCoeff_eq_zero_of_flipBit_inv hlo_inv hi_sd,
              fourierCoeff_eq_zero_of_flipBit_inv hhi_inv hi_sd]
            set a := fourierCoeff (boolToSign ∘ lo₀.eval) S
            set b := fourierCoeff (boolToSign ∘ hi₁.eval) S
            rw [show a + b + 0 - 0 = a + b by ring, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            have h2 := abs_add_le a b
            linarith
          calc
            (∑ S ∈ P_all.filter (fun S => ¬i ∈ S),
                |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.node i lo₀ hi₁).eval) S|)
              ≤ ∑ S ∈ P_all.filter (fun S => ¬i ∈ S),
                  ((1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo₀.eval) S| +
                   (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi₁.eval) S|) :=
                Finset.sum_le_sum hterm_out
            _ ≤ ∑ S ∈ P_all,
                  ((1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo₀.eval) S| +
                   (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi₁.eval) S|) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity)
            _ = (1 / 2 : ℝ) * (∑ S ∈ P_all, |fourierCoeff (boolToSign ∘ lo₀.eval) S|) +
                (1 / 2 : ℝ) * (∑ S ∈ P_all, |fourierCoeff (boolToSign ∘ hi₁.eval) S|) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ (1 / 2 : ℝ) * (Nat.choose M (k' + 1) : ℝ) +
                (1 / 2 : ℝ) * (Nat.choose M (k' + 1) : ℝ) :=
                add_le_add (mul_le_mul_of_nonneg_left (ih lo₀ hlo₀_d (k' + 1)) (by norm_num))
                  (mul_le_mul_of_nonneg_left (ih hi₁ hhi₁_d (k' + 1)) (by norm_num))
            _ = (Nat.choose M (k' + 1) : ℝ) := by ring
        have hpascal : (Nat.choose (M + 1) (k' + 1) : ℝ) =
            (Nat.choose M k' : ℝ) + (Nat.choose M (k' + 1) : ℝ) := by
          rw [Nat.choose_succ_succ]
          push_cast
          ring
        linarith

/-- **Decision-Tree Level-`k` Fourier `L_1` Bound**:
every `T : DecisionTree n` satisfies `∑_{|S| = k} |T̂(S)| ≤ Nat.choose T.depth k`. -/
theorem dt_level_l1_fourier_bound {n : ℕ} (T : DecisionTree n) (k : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      |fourierCoeff (boolToSign ∘ T.eval) S|) ≤ (Nat.choose T.depth k : ℝ) :=
  dt_level_l1_fourier_bound_aux T.depth T le_rfl k

/-- Hockey-stick tail-sum identity for binomial coefficients. -/
theorem nat_choose_eq_tail_sum {k n : ℕ} (hk1 : 1 ≤ k) :
    ∀ d : ℕ, d ≤ n →
      (Nat.choose d k : ℝ) =
        ∑ t ∈ Finset.Icc k n, if t ≤ d then (Nat.choose (t - 1) (k - 1) : ℝ) else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  rw [Nat.add_sub_cancel]
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.choose_zero_succ, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht1 : m + 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hnot : ¬t ≤ 0 := by omega
    simp only [hnot, ↓reduceIte]
  | succ d ih =>
    intro hdn
    have hd_le : d ≤ n := by omega
    rw [Nat.choose_succ_succ, Nat.cast_add, ih hd_le]
    by_cases hmd : m ≤ d
    · have hmem : d + 1 ∈ Finset.Icc (m + 1) n := Finset.mem_Icc.mpr ⟨by omega, hdn⟩
      have hsplit : ∀ t ∈ Finset.Icc (m + 1) n,
          (if t ≤ d + 1 then (Nat.choose (t - 1) m : ℝ) else 0) =
            (if t ≤ d then (Nat.choose (t - 1) m : ℝ) else 0) +
              (if t = d + 1 then (Nat.choose d m : ℝ) else 0) := by
        intro t _
        by_cases htd : t ≤ d
        · have hle : t ≤ d + 1 := by omega
          have hne : t ≠ d + 1 := by omega
          simp only [hle, htd, hne, ↓reduceIte, add_zero]
        · by_cases heq : t = d + 1
          · subst heq
            simp only [le_rfl, htd, ↓reduceIte, Nat.add_sub_cancel, zero_add]
          · have hnle : ¬t ≤ d + 1 := by omega
            simp only [hnle, htd, heq, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [hmem, ↓reduceIte]
      ring
    · have hchoose0 : Nat.choose d m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hchoose0, Nat.cast_zero, zero_add]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_lo : m + 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have h1 : ¬t ≤ d + 1 := by omega
      have h2 : ¬t ≤ d := by omega
      simp only [h1, h2, ↓reduceIte]

/-- Negative-binomial prefix sum bound `∑_{j = 0}^M C(j + m, m) (1/2)^{j + m + 1} ≤ 1`. -/
theorem negBinom_half_partial_le_one :
    ∀ (m M : ℕ),
      (∑ j ∈ Finset.range (M + 1),
        (Nat.choose (j + m) m : ℝ) * (1 / 2 : ℝ) ^ (j + m + 1)) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro M
    have h0 : ∀ j : ℕ, (Nat.choose (j + 0) 0 : ℝ) * (1 / 2 : ℝ) ^ (j + 0 + 1) =
        (1 / 2 : ℝ) ^ (j + 1) := fun j => by simp
    simp_rw [h0]
    have himg : (Finset.range (M + 1)).image (· + 1) = Finset.Icc 1 (M + 1) := by
      ext t
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro ht; exact ⟨t - 1, by omega, by omega⟩
    rw [← Finset.sum_image (f := fun t => (1 / 2 : ℝ) ^ t) (fun _ _ _ _ h => Nat.succ.inj h), himg]
    exact sum_half_pow_Icc_le_one (M + 1)
  | succ m ih =>
    intro M
    let S (u K : ℕ) : ℝ :=
      ∑ j ∈ Finset.range (K + 1), (Nat.choose (j + u) u : ℝ) * (1 / 2 : ℝ) ^ (j + u + 1)
    change S (m + 1) M ≤ 1
    cases M with
    | zero =>
      dsimp only [S]
      rw [Finset.range_one, Finset.sum_singleton, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
      exact pow_le_one₀ (by positivity) (by norm_num)
    | succ M' =>
      have htel : S (m + 1) (M' + 1) ≤
          (1 / 2 : ℝ) * S (m + 1) M' + (1 / 2 : ℝ) * S m (M' + 1) := by
        dsimp only [S]
        rw [Finset.sum_range_succ' _ (M' + 1)]
        have h0_term :
            (Nat.choose (0 + (m + 1)) (m + 1) : ℝ) * (1 / 2 : ℝ) ^ (0 + (m + 1) + 1) =
            (1 / 2 : ℝ) * ((Nat.choose (0 + m) m : ℝ) * (1 / 2 : ℝ) ^ (0 + m + 1)) := by
          simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_succ]
          ring
        have hsucc_term : ∀ j : ℕ,
            (Nat.choose (j + 1 + (m + 1)) (m + 1) : ℝ) * (1 / 2 : ℝ) ^ (j + 1 + (m + 1) + 1) =
              (1 / 2 : ℝ) * ((Nat.choose (j + (m + 1)) (m + 1) : ℝ) *
                  (1 / 2 : ℝ) ^ (j + (m + 1) + 1)) +
              (1 / 2 : ℝ) * ((Nat.choose (j + 1 + m) m : ℝ) *
                  (1 / 2 : ℝ) ^ (j + 1 + m + 1)) := by
          intro j
          have hpascal_nat : Nat.choose (j + 1 + (m + 1)) (m + 1) =
              Nat.choose (j + (m + 1)) (m + 1) + Nat.choose (j + 1 + m) m := by
            have h1 : j + 1 + (m + 1) = (j + m + 1) + 1 := by omega
            have h2 : j + m + 1 = j + (m + 1) := by omega
            have h3 : j + m + 1 = j + 1 + m := by omega
            rw [h1, Nat.choose_succ_succ]
            change Nat.choose (j + m + 1) m + Nat.choose (j + m + 1) (m + 1) = _
            rw [← h2, ← h3]
            exact add_comm _ _
          have hpascal : (Nat.choose (j + 1 + (m + 1)) (m + 1) : ℝ) =
              (Nat.choose (j + (m + 1)) (m + 1) : ℝ) + (Nat.choose (j + 1 + m) m : ℝ) := by
            exact_mod_cast hpascal_nat
          rw [hpascal]
          have hp1 : (1 / 2 : ℝ) ^ (j + 1 + (m + 1) + 1) =
              (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j + (m + 1) + 1) := by
            have he : j + 1 + (m + 1) + 1 = (j + (m + 1) + 1) + 1 := by omega
            rw [he, pow_succ]
            ring
          have hp2 : (1 / 2 : ℝ) ^ (j + (m + 1) + 1) = (1 / 2 : ℝ) ^ (j + 1 + m + 1) := by
            congr 1; omega
          rw [hp1]
          conv_lhs => rhs; rw [hp2]
          ring
        simp_rw [hsucc_term, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h0_term, Finset.sum_range_succ' _ (M' + 1)]
        linarith
      have hmono : S (m + 1) M' ≤ S (m + 1) (M' + 1) := by
        dsimp only [S]
        conv_rhs => rw [Finset.sum_range_succ]
        have hnn : 0 ≤ (Nat.choose (M' + 1 + (m + 1)) (m + 1) : ℝ) *
            (1 / 2 : ℝ) ^ (M' + 1 + (m + 1) + 1) := by positivity
        linarith
      have hih := ih (M' + 1)
      change S m (M' + 1) ≤ 1 at hih
      linarith

/-- **Tal's (2017) All-Level `L_1` Fourier Tail Bound from Half-Point Criticality**:
if `f : BoolFunc n` satisfies `IsCriticalAtHalf f lam` with `1 ≤ lam`, then for every `k ≥ 1`,
`∑_{|S| = k} |fourierCoeff (boolToSign ∘ f) S| ≤ (2 * lam) ^ k`. -/
theorem criticalityAtHalf_level_l1_fourier_bound {n : ℕ} {f : BoolFunc n} {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hcrit : IsCriticalAtHalf f lam) {k : ℕ} (hk1 : 1 ≤ k) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      |fourierCoeff (boolToSign ∘ f) S|) ≤ (2 * lam) ^ k := by
  let p : ℝ := 1 / (2 * lam)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by linarith)]
    linarith
  have hpt : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      p ^ k * |fourierCoeff (boolToSign ∘ f) S| ≤
        ∑ ρ : Restriction n, rpWeight p ρ * |fourierCoeff (boolToSign ∘ restrictFunc f ρ) S| := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have havg := rp_restricted_fourierCoeff_avg p f S
    rw [hScard] at havg
    have habs : p ^ k * |fourierCoeff (boolToSign ∘ f) S| =
        |∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
          rpWeight p ρ * fourierCoeff (boolToSign ∘ restrictFunc f ρ) S| := by
      rw [havg, abs_mul, abs_of_nonneg (pow_nonneg hp_pos.le k)]
    rw [habs]
    calc
      |∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
          rpWeight p ρ * fourierCoeff (boolToSign ∘ restrictFunc f ρ) S|
        ≤ ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
            |rpWeight p ρ * fourierCoeff (boolToSign ∘ restrictFunc f ρ) S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => S ⊆ ρ.free),
            rpWeight p ρ * |fourierCoeff (boolToSign ∘ restrictFunc f ρ) S| := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [abs_mul, abs_of_nonneg (rpWeight_nonneg hp_pos.le hp1 ρ)]
      _ ≤ ∑ ρ : Restriction n,
            rpWeight p ρ * |fourierCoeff (boolToSign ∘ restrictFunc f ρ) S| :=
          Finset.sum_le_univ_sum_of_nonneg fun ρ =>
            mul_nonneg (rpWeight_nonneg hp_pos.le hp1 ρ) (abs_nonneg _)
  have hpk_sum : p ^ k *
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        |fourierCoeff (boolToSign ∘ f) S|) ≤ 1 := by
    rw [Finset.mul_sum]
    calc
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          p ^ k * |fourierCoeff (boolToSign ∘ f) S|)
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ ρ : Restriction n,
              rpWeight p ρ * |fourierCoeff (boolToSign ∘ restrictFunc f ρ) S| :=
          Finset.sum_le_sum hpt
      _ = ∑ ρ : Restriction n, rpWeight p ρ *
            (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              |fourierCoeff (boolToSign ∘ restrictFunc f ρ) S|) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ ρ : Restriction n,
            rpWeight p ρ * (Nat.choose (dtDepth (restrictFunc f ρ)) k : ℝ) := by
          refine Finset.sum_le_sum fun ρ _ => ?_
          obtain ⟨T, hT, hdepth⟩ :=
            Cslib.DecisionTree.exists_computes_depth_eq_complexity (restrictFunc f ρ)
          refine mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp_pos.le hp1 ρ)
          have hTeq : T.eval = restrictFunc f ρ := Cslib.DecisionTree.computes_iff.mp hT
          conv_lhs => rw [← hTeq]
          exact le_trans (dt_level_l1_fourier_bound T k)
            (Nat.cast_le.mpr (Nat.choose_le_choose k (le_of_eq hdepth)))
      _ = ∑ t ∈ Finset.Icc k n, (Nat.choose (t - 1) (k - 1) : ℝ) * rpDtTail p f t := by
          have htail_pt : ∀ ρ : Restriction n,
              rpWeight p ρ * (Nat.choose (dtDepth (restrictFunc f ρ)) k : ℝ) =
                ∑ t ∈ Finset.Icc k n,
                  if t ≤ dtDepth (restrictFunc f ρ) then
                    (Nat.choose (t - 1) (k - 1) : ℝ) * rpWeight p ρ
                  else 0 := by
            intro ρ
            have hle_n : dtDepth (restrictFunc f ρ) ≤ n := by
              simpa [Fintype.card_fin] using
                Cslib.DecisionTree.complexity_le_card (restrictFunc f ρ)
            rw [nat_choose_eq_tail_sum hk1 _ hle_n, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
          simp_rw [htail_pt]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          rfl
      _ ≤ ∑ t ∈ Finset.Icc k n, (Nat.choose (t - 1) (k - 1) : ℝ) * (1 / 2 : ℝ) ^ t := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact mul_le_mul_of_nonneg_left (hcrit t) (by positivity)
      _ ≤ 1 := by
          by_cases hkn : k ≤ n
          · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
            rw [Nat.add_sub_cancel]
            have himg : Finset.Icc (m + 1) n =
                (Finset.range (n - (m + 1) + 1)).image (fun j => j + m + 1) := by
              ext t
              simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
              constructor
              · intro ht; exact ⟨t - (m + 1), by omega, by omega⟩
              · rintro ⟨j, hj, rfl⟩; omega
            rw [himg, Finset.sum_image (fun _ _ _ _ h => by omega)]
            have hcongr :
                (∑ j ∈ Finset.range (n - (m + 1) + 1),
                  (Nat.choose (j + m + 1 - 1) m : ℝ) * (1 / 2 : ℝ) ^ (j + m + 1)) =
                ∑ j ∈ Finset.range (n - (m + 1) + 1),
                  (Nat.choose (j + m) m : ℝ) * (1 / 2 : ℝ) ^ (j + m + 1) := by
              refine Finset.sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel]
            rw [hcongr]
            exact negBinom_half_partial_le_one m (n - (m + 1))
          · have hemp : Finset.Icc k n = ∅ := Finset.Icc_eq_empty hkn
            rw [hemp, Finset.sum_empty]
            norm_num
  have hp_pos_k : 0 < p ^ k := pow_pos hp_pos k
  have hrhs_eq : 1 = p ^ k * (2 * lam) ^ k := by
    rw [← mul_pow]
    dsimp only [p]
    have h2l : 2 * lam ≠ 0 := by linarith
    field_simp [h2l]
    simp
  rw [hrhs_eq] at hpk_sum
  exact le_of_mul_le_mul_left hpk_sum hp_pos_k

/-- Tal's (2017) all-level `L_1` Fourier bound from full criticality `IsCritical f lam`. -/
theorem criticality_level_l1_fourier_bound {n : ℕ} {f : BoolFunc n} {lam : ℝ}
    (hlam1 : 1 ≤ lam) (hcrit : IsCritical f lam) {k : ℕ} (hk1 : 1 ≤ k) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      |fourierCoeff (boolToSign ∘ f) S|) ≤ (2 * lam) ^ k :=
  criticalityAtHalf_level_l1_fourier_bound hlam1 (hcrit.toAtHalf hlam1) hk1


end Papers.arxiv_2301_10102
