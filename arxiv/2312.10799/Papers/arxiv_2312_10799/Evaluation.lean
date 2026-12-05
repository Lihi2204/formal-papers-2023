module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Explicit Hilbert's
   Nullstellensatz over the division ring of quaternions", arXiv:2312.10799 (arXiv:2312.10799v1),
   https://arxiv.org/abs/2312.10799v1, DOI: https://doi.org/10.1016/j.jalgebra.2024.04.030.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Nullstellensatz.Quaternionic.AlonParan
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Polynomial Evaluation over Division Rings and Weak Quaternionic Nullstellensatz

This module formalizes Section 1 (classical Hilbert's Nullstellensatz over `ℂ`), the right-power
sum left ideals appearing in Condition `(1.1)`, Subsection 2.1 (evaluation of central-variable
polynomials over division rings and the twisted product formula), and Subsection 2.2 (zero loci,
vanishing left ideals, and the weak Nullstellensatz over `ℍ`) of Masood Aryapoor, *Hilbert's
Nullstellensatz over quaternions* (*Explicit Hilbert's Nullstellensatz over the division ring of
quaternions*), `arXiv:2312.10799v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_10799.hilbert_nullstellensatz_complex`,
  `Papers.arxiv_2312_10799.mem_vanishingIdeal_zeroLocus_complex_iff`: classical Hilbert's
  Nullstellensatz over `ℂ[x₁, …, xₙ]`.
* `Papers.arxiv_2312_10799.rightPowerSum`, `Papers.arxiv_2312_10799.mem_rightPowerSum_iff`:
  the right-power sum left ideal `I + I G + I G² + ⋯ + I G^N`.
* `Papers.arxiv_2312_10799.pointLeftIdeal`,
  `Papers.arxiv_2312_10799.existsUnique_eval_sub_mem_pointLeftIdeal`: existence and uniqueness
  of evaluation `F(p)` modulo `∑ m, K[x₁, …, xₙ](x_m - a_m)` for `p ∈ K^n_c`.
* `Papers.arxiv_2312_10799.commEval_mul_cases`,
  `Papers.arxiv_2312_10799.commEval_mul_product_formula`,
  `Papers.arxiv_2312_10799.product_formula_printed_counterexample_const`,
  `Papers.arxiv_2312_10799.product_formula_printed_counterexample_linear`: repaired twisted
  product formula `(FG)(p) = F(G(p) p G(p)⁻¹) G(p)` when `G(p) ≠ 0`, together with genuine-carrier
  counterexamples refuting the unmultiplied formula printed in Equation `(2.1)`.
* `Papers.arxiv_2312_10799.weak_nullstellensatz_quaternions`: weak Nullstellensatz over `ℍ`.

## Source correspondence

Cites `StrongNullestellensatzOverH.tex` (`arXiv:2312.10799v1`):

* Section 1, unlabelled theorem (`StrongNullestellensatzOverH.tex:52-54`) —
  `hilbert_nullstellensatz_complex`, `mem_vanishingIdeal_zeroLocus_complex_iff`.
* Equation `\label{eq: aF}` (`StrongNullestellensatzOverH.tex:58-60`) —
  `rightPowerSum`, `mem_rightPowerSum_iff`.
* Subsection 2.1 (`StrongNullestellensatzOverH.tex:82-101`) and Equation
  `\label{equ: product formula}` (`StrongNullestellensatzOverH.tex:88-94`) —
  `pointLeftIdeal`, `pointLeftIdeal_eq_spanCentralXSubSingleZero`,
  `existsUnique_eval_sub_mem_pointLeftIdeal`,
  `commConj_mem_commPointSet_of_ne_zero`, `commEval_mul_cases`, `commEval_mul_product_formula`,
  `product_formula_printed_counterexample_const`,
  `product_formula_printed_counterexample_linear`,
  `not_product_formula_printed_quaternion`, `not_product_formula_printed`.
* Subsection 2.2 (`StrongNullestellensatzOverH.tex:105-114`) and
  `\label{thm: Weak Nullstellensatz over quaternions}` (`StrongNullestellensatzOverH.tex:112-114`) —
  `commEval_mul_eq_zero_of_vanishes_on`, `mem_commVanishingIdeal_of_subset`,
  `weak_nullstellensatz_quaternions`.

## Formalization notes

In Subsection 2.1, Equation `(2.1)` (`\label{equ: product formula}`,
`StrongNullestellensatzOverH.tex:88-94`), the nonzero branch `G(p) ≠ 0` is printed as
`F(G(p) p G(p)⁻¹)` without the trailing factor `G(p)`. Over `ℍ[x₁]`, both `(F, G, p) = (1, 2, 0)`
(`product_formula_printed_counterexample_const`) and `(F, G, p) = (x₁, i, i)`
(`product_formula_printed_counterexample_linear`) satisfy `p ∈ ℍ¹_c` and `G(p) ≠ 0` while refuting
the unmultiplied formula (`not_product_formula_printed_quaternion`,
`not_product_formula_printed`). The sharp repaired identity multiplying on the right by `G(p)` is
proved in `commEval_mul_cases` and `commEval_mul_product_formula`; see
`Papers/arxiv_2312_10799/README.md`.
-/

public section

namespace Papers.arxiv_2312_10799

open scoped Quaternion

/-! ### Section 1: Classical Hilbert's Nullstellensatz over Complex Numbers -/

section ComplexNullstellensatz

private lemma mem_radical_iff_exists_one_le {R : Type*} [CommSemiring R] (I : Ideal R) (F : R) :
    F ∈ I.radical ↔ ∃ N : ℕ, 1 ≤ N ∧ F ^ N ∈ I := by
  rw [Ideal.mem_radical_iff]
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun ⟨N, _, hN⟩ ↦ ⟨N, hN⟩⟩
  rcases eq_or_ne N 0 with rfl | hne
  · rw [pow_zero] at hN
    exact ⟨1, le_rfl, by simpa using I.mul_mem_left F hN⟩
  · exact ⟨N, Nat.one_le_iff_ne_zero.mpr hne, hN⟩

/-- Vanishing-ideal formulation of Hilbert's Nullstellensatz over `ℂ[x₁, …, xₙ]`. -/
theorem mem_vanishingIdeal_zeroLocus_complex_iff {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (F : MvPolynomial (Fin n) ℂ) :
    F ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) ↔
      ∃ N : ℕ, 1 ≤ N ∧ F ^ N ∈ I := by
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, mem_radical_iff_exists_one_le]

/-- **Hilbert's Nullstellensatz over complex numbers**: a polynomial
`F : MvPolynomial (Fin n) ℂ` vanishes on the zero locus of an ideal `I` of `ℂ[x₁, …, xₙ]` if and
only if there exists a natural number `N ≥ 1` such that `F ^ N ∈ I`. -/
theorem hilbert_nullstellensatz_complex {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (F : MvPolynomial (Fin n) ℂ) :
    (∀ p ∈ MvPolynomial.zeroLocus ℂ I, MvPolynomial.eval p F = 0) ↔
      ∃ N : ℕ, 1 ≤ N ∧ F ^ N ∈ I := by
  rw [← mem_vanishingIdeal_zeroLocus_complex_iff, MvPolynomial.mem_vanishingIdeal_iff]
  simp only [MvPolynomial.aeval_eq_eval]

end ComplexNullstellensatz

/-! ### Finite Right-Power Sums `I + I G + I G² + ⋯ + I G^N` -/

section RightPowerSum

variable {R : Type*} [Semiring R]

/-- The `N`-th right-power sum left ideal `I + I G + I G² + ⋯ + I G^N` of a left ideal `I` of a
semiring `R` along `G : R`, defined as `∑ k ∈ Finset.range (N + 1), I · G^k`. -/
def rightPowerSum (I : Ideal R) (G : R) (N : ℕ) : Ideal R :=
  ∑ k ∈ Finset.range (N + 1), Submodule.map (LinearMap.mulRight R (G ^ k)) I

/-- Definitional expansion of `rightPowerSum`. -/
theorem rightPowerSum_def (I : Ideal R) (G : R) (N : ℕ) :
    rightPowerSum I G N =
      ∑ k ∈ Finset.range (N + 1), Submodule.map (LinearMap.mulRight R (G ^ k)) I := by
  rfl

@[simp]
theorem rightPowerSum_zero (I : Ideal R) (G : R) : rightPowerSum I G 0 = I := by
  have hid : LinearMap.mulRight R (1 : R) = LinearMap.id := LinearMap.ext fun z ↦ mul_one z
  rw [rightPowerSum_def, Finset.range_one, Finset.sum_singleton, pow_zero, hid, Submodule.map_id]

/-- Step decomposition `rightPowerSum I G (N + 1) = rightPowerSum I G N + I G^(N + 1)`. -/
theorem rightPowerSum_succ (I : Ideal R) (G : R) (N : ℕ) :
    rightPowerSum I G (N + 1) =
      rightPowerSum I G N + Submodule.map (LinearMap.mulRight R (G ^ (N + 1))) I := by
  rw [rightPowerSum_def, Finset.sum_range_succ, ← rightPowerSum_def]

/-- Monotonicity of `rightPowerSum` in the left ideal `I`. -/
theorem rightPowerSum_mono_left {I J : Ideal R} (h : I ≤ J) (G : R) (N : ℕ) :
    rightPowerSum I G N ≤ rightPowerSum J G N := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    rw [rightPowerSum_succ, rightPowerSum_succ]
    exact sup_le_sup ih (Submodule.map_mono h)

/-- Monotonicity of `rightPowerSum` in the degree bound `N`. -/
theorem rightPowerSum_mono_right (I : Ideal R) (G : R) {M N : ℕ} (h : M ≤ N) :
    rightPowerSum I G M ≤ rightPowerSum I G N := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    rw [rightPowerSum_succ]
    exact le_trans ih le_sup_left

/-- Every left ideal `I` is contained in `rightPowerSum I G N`. -/
theorem le_rightPowerSum (I : Ideal R) (G : R) (N : ℕ) : I ≤ rightPowerSum I G N :=
  (rightPowerSum_zero I G).symm.trans_le (rightPowerSum_mono_right I G (Nat.zero_le N))

/-- Explicit finite-sum membership criterion for `rightPowerSum I G N`: an element `H` belongs to
`I + I G + ⋯ + I G^N` if and only if `H = ∑ m ∈ Finset.range (N + 1), g m * G ^ m` for elements
`g 0, …, g N ∈ I`. -/
@[simp]
theorem mem_rightPowerSum_iff {I : Ideal R} {G H : R} {N : ℕ} :
    H ∈ rightPowerSum I G N ↔
      ∃ g : ℕ → R, (∀ m ≤ N, g m ∈ I) ∧ H = ∑ m ∈ Finset.range (N + 1), g m * G ^ m := by
  induction N generalizing H with
  | zero =>
    rw [rightPowerSum_zero]
    constructor
    · intro hH
      exact ⟨fun _ ↦ H, fun _ _ ↦ hH, by simp⟩
    · rintro ⟨g, hg, rfl⟩
      simpa using hg 0 le_rfl
  | succ N ih =>
    rw [rightPowerSum_succ, Submodule.add_eq_sup, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, z, hz, rfl⟩
      rw [Submodule.mem_map] at hz
      rcases hz with ⟨a, haI, rfl⟩
      obtain ⟨g, hg, rfl⟩ := ih.mp hu
      refine ⟨fun m ↦ if m = N + 1 then a else g m, fun m hm ↦ ?_, ?_⟩
      · by_cases h : m = N + 1
        · simp [h, haI]
        · simpa [h] using hg m (by omega)
      · conv_rhs => rw [Finset.sum_range_succ]
        simp only [ite_true, LinearMap.mulRight_apply]
        refine congrArg (· + a * G ^ (N + 1)) (Finset.sum_congr rfl fun m hm ↦ ?_)
        have hmne : m ≠ N + 1 := Nat.ne_of_lt (Finset.mem_range.mp hm)
        simp [hmne]
    · rintro ⟨g, hg, rfl⟩
      rw [Finset.sum_range_succ]
      refine ⟨_, ih.mpr ⟨g, fun m hm ↦ hg m (Nat.le_succ_of_le hm), rfl⟩,
        g (N + 1) * G ^ (N + 1),
        Submodule.mem_map.mpr ⟨g (N + 1), hg (N + 1) le_rfl, rfl⟩, rfl⟩

/-- `G ^ N ∈ rightPowerSum I G N` holds for some `N : ℕ` if and only if it holds for some
`N ≥ 1`. -/
theorem exists_pow_mem_rightPowerSum_iff_one_le {I : Ideal R} {G : R} :
    (∃ N : ℕ, G ^ N ∈ rightPowerSum I G N) ↔
      ∃ N : ℕ, 1 ≤ N ∧ G ^ N ∈ rightPowerSum I G N := by
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun ⟨N, _, hN⟩ ↦ ⟨N, hN⟩⟩
  rcases eq_or_ne N 0 with rfl | hne
  · rw [rightPowerSum_zero, pow_zero] at hN
    refine ⟨1, le_rfl, ?_⟩
    rw [rightPowerSum_succ, Submodule.add_eq_sup, pow_one]
    exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨1, hN, one_mul G⟩)
  · exact ⟨N, Nat.one_le_iff_ne_zero.mpr hne, hN⟩

end RightPowerSum

section ScalarMulBridge

/-- Left multiplication by the constant polynomial `single 0 a` in `AddMonoidAlgebra R (σ →₀ ℕ)`
coincides with scalar multiplication `a • F`. -/
theorem single_zero_mul_eq_smul {R σ : Type*} [Semiring R] (a : R)
    (F : AddMonoidAlgebra R (σ →₀ ℕ)) :
    AddMonoidAlgebra.single (0 : σ →₀ ℕ) a * F = a • F := by
  have hsum : F = F.coeff.sum AddMonoidAlgebra.single := by
    ext m
    simp
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [Finsupp.mul_sum, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.smul_single, smul_eq_mul]

end ScalarMulBridge

/-! ### Subsection 2.1: Evaluation of Polynomials over Division Rings -/

section DivisionRingEvaluation

private lemma submodule_sum_eq_sup {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : Finset ι) (f : ι → Submodule R M) :
    ∑ i ∈ s, f i = s.sup f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sup_insert, ih, Submodule.add_eq_sup]

/-- The left ideal `∑_{m=1}^n K[x₁, …, xₙ](x_m - a_m)` of `K[x₁, …, xₙ]` associated to a point
`p = (a₁, …, aₙ) ∈ K^n`. -/
noncomputable def pointLeftIdeal {K : Type*} [Ring K] {n : ℕ} (p : Fin n → K) :
    Ideal (AddMonoidAlgebra K (Fin n →₀ ℕ)) :=
  ∑ m : Fin n, Ideal.span {AddMonoidAlgebra.centralX K m - AddMonoidAlgebra.single 0 (p m)}

/-- Definitional expansion of `pointLeftIdeal`. -/
theorem pointLeftIdeal_def {K : Type*} [Ring K] {n : ℕ} (p : Fin n → K) :
    pointLeftIdeal p =
      ∑ m : Fin n,
        Ideal.span {AddMonoidAlgebra.centralX K m - AddMonoidAlgebra.single 0 (p m)} := by
  rfl

/-- `pointLeftIdeal p` coincides with `AddMonoidAlgebra.spanCentralXSubSingleZero K p`. -/
theorem pointLeftIdeal_eq_spanCentralXSubSingleZero {K : Type*} [Ring K] {n : ℕ}
    (p : Fin n → K) :
    pointLeftIdeal p = AddMonoidAlgebra.spanCentralXSubSingleZero K p := by
  rw [pointLeftIdeal_def, submodule_sum_eq_sup]
  refine le_antisymm (Finset.sup_le fun m _ ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (Set.mem_range_self m)
  · rintro _ ⟨m, rfl⟩
    have hm : Ideal.span {AddMonoidAlgebra.centralX K m - AddMonoidAlgebra.single 0 (p m)} ≤
        Finset.univ.sup (fun i : Fin n ↦
          Ideal.span {AddMonoidAlgebra.centralX K i - AddMonoidAlgebra.single 0 (p i)}) :=
      Finset.le_sup (f := fun i : Fin n ↦
        Ideal.span {AddMonoidAlgebra.centralX K i - AddMonoidAlgebra.single 0 (p i)})
        (Finset.mem_univ m)
    exact hm (Ideal.subset_span rfl)

private lemma commEval_eq_zero_of_mem_pointLeftIdeal {K : Type*} [Ring K] {n : ℕ} {p : Fin n → K}
    (hp : p ∈ AddMonoidAlgebra.commPointSet K (Fin n))
    {H : AddMonoidAlgebra K (Fin n →₀ ℕ)} (hH : H ∈ pointLeftIdeal p) :
    AddMonoidAlgebra.commEval p H = 0 := by
  rw [pointLeftIdeal_def, submodule_sum_eq_sup] at hH
  have hle : Finset.univ.sup (fun m : Fin n ↦
      Ideal.span {AddMonoidAlgebra.centralX K m - AddMonoidAlgebra.single 0 (p m)}) ≤
      AddMonoidAlgebra.commVanishingIdeal ({p} : Set (Fin n → K)) := by
    refine Finset.sup_le fun m _ ↦ ?_
    rw [Ideal.span_singleton_le_iff_mem, AddMonoidAlgebra.mem_commVanishingIdeal_iff]
    rintro q rfl hq
    rw [AddMonoidAlgebra.commEval_sub, AddMonoidAlgebra.commEval_centralX hq m,
      AddMonoidAlgebra.commEval_single_zero hq, sub_self]
  exact (AddMonoidAlgebra.mem_commVanishingIdeal_iff.mp (hle hH)) p (Set.mem_singleton p) hp

private lemma single_one_sub_commMonomialEval_mem_pointLeftIdeal {K : Type*} [Ring K] {n : ℕ}
    {p : Fin n → K} (hp : p ∈ AddMonoidAlgebra.commPointSet K (Fin n)) (d : Fin n →₀ ℕ) :
    AddMonoidAlgebra.single d (1 : K) -
        AddMonoidAlgebra.single 0 (AddMonoidAlgebra.commMonomialEval p hp d) ∈
      pointLeftIdeal p := by
  induction d using Finsupp.induction with
  | zero =>
    rw [AddMonoidAlgebra.commMonomialEval_zero, sub_self]
    exact (pointLeftIdeal p).zero_mem
  | @single_add m k d hmd hk ih =>
    have hpow : ∀ t : ℕ,
        AddMonoidAlgebra.single (Finsupp.single m t + d) (1 : K) -
            AddMonoidAlgebra.single 0
              (p m ^ t * AddMonoidAlgebra.commMonomialEval p hp d) ∈
          pointLeftIdeal p := by
      intro t
      induction t with
      | zero => simpa using ih
      | succ t iht =>
        have hgen : AddMonoidAlgebra.centralX K m - AddMonoidAlgebra.single 0 (p m) ∈
            pointLeftIdeal p := by
          rw [pointLeftIdeal_def, submodule_sum_eq_sup]
          have hm : Ideal.span {AddMonoidAlgebra.centralX K m - AddMonoidAlgebra.single 0 (p m)} ≤
              Finset.univ.sup (fun i : Fin n ↦
                Ideal.span {AddMonoidAlgebra.centralX K i - AddMonoidAlgebra.single 0 (p i)}) :=
            Finset.le_sup (f := fun i : Fin n ↦
              Ideal.span {AddMonoidAlgebra.centralX K i - AddMonoidAlgebra.single 0 (p i)})
              (Finset.mem_univ m)
          exact hm (Ideal.subset_span rfl)
        have hmem :
            AddMonoidAlgebra.single (Finsupp.single m t + d) (1 : K) *
                (AddMonoidAlgebra.centralX K m - AddMonoidAlgebra.single 0 (p m)) +
              AddMonoidAlgebra.single 0 (p m) *
                (AddMonoidAlgebra.single (Finsupp.single m t + d) (1 : K) -
                  AddMonoidAlgebra.single 0
                    (p m ^ t * AddMonoidAlgebra.commMonomialEval p hp d)) ∈
              pointLeftIdeal p :=
          (pointLeftIdeal p).add_mem ((pointLeftIdeal p).mul_mem_left _ hgen)
            ((pointLeftIdeal p).mul_mem_left _ iht)
        have heq :
            AddMonoidAlgebra.single (Finsupp.single m t + d) (1 : K) *
                (AddMonoidAlgebra.centralX K m - AddMonoidAlgebra.single 0 (p m)) +
              AddMonoidAlgebra.single 0 (p m) *
                (AddMonoidAlgebra.single (Finsupp.single m t + d) (1 : K) -
                  AddMonoidAlgebra.single 0
                    (p m ^ t * AddMonoidAlgebra.commMonomialEval p hp d)) =
              AddMonoidAlgebra.single (Finsupp.single m (t + 1) + d) (1 : K) -
                AddMonoidAlgebra.single 0
                  (p m ^ (t + 1) * AddMonoidAlgebra.commMonomialEval p hp d) := by
          have hcomm_mon :
              AddMonoidAlgebra.single (Finsupp.single m t + d) (1 : K) *
                  AddMonoidAlgebra.single 0 (p m) =
                AddMonoidAlgebra.single 0 (p m) *
                  AddMonoidAlgebra.single (Finsupp.single m t + d) (1 : K) :=
            AddMonoidAlgebra.single_one_commute _ _
          have hexp : (Finsupp.single m t + d) + Finsupp.single m 1 =
              Finsupp.single m (t + 1) + d := by
            rw [add_right_comm, ← Finsupp.single_add]
          have h1 : AddMonoidAlgebra.single (Finsupp.single m t + d) (1 : K) *
              AddMonoidAlgebra.centralX K m =
              AddMonoidAlgebra.single (Finsupp.single m (t + 1) + d) (1 : K) := by
            rw [AddMonoidAlgebra.centralX_def, AddMonoidAlgebra.single_mul_single, hexp, mul_one]
          have h2 : AddMonoidAlgebra.single (0 : Fin n →₀ ℕ) (p m) *
              AddMonoidAlgebra.single 0 (p m ^ t * AddMonoidAlgebra.commMonomialEval p hp d) =
              AddMonoidAlgebra.single 0
                (p m ^ (t + 1) * AddMonoidAlgebra.commMonomialEval p hp d) := by
            rw [AddMonoidAlgebra.single_mul_single, zero_add, pow_succ', mul_assoc]
          rw [mul_sub, mul_sub, h1, hcomm_mon, h2]
          abel
        rwa [heq] at hmem
    rw [AddMonoidAlgebra.commMonomialEval_add, AddMonoidAlgebra.commMonomialEval_single]
    exact hpow k

private lemma single_zero_sum {K ι : Type*} [Semiring K] (s : Finset ι) (f : ι → K)
    {M : Type*} [Zero M] :
    AddMonoidAlgebra.single (0 : M) (∑ i ∈ s, f i) =
      ∑ i ∈ s, AddMonoidAlgebra.single (0 : M) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.single_add, ih]

/-- For every commuting point `p ∈ K^n_c` and polynomial `F ∈ K[x₁, …, xₙ]`, `F - F(p)` belongs
to `∑_{m=1}^n K[x₁, …, xₙ](x_m - a_m)`. -/
theorem commEval_sub_mem_pointLeftIdeal {K : Type*} [DivisionRing K] {n : ℕ} {p : Fin n → K}
    (hp : p ∈ AddMonoidAlgebra.commPointSet K (Fin n))
    (F : AddMonoidAlgebra K (Fin n →₀ ℕ)) :
    F - AddMonoidAlgebra.single 0 (AddMonoidAlgebra.commEval p F) ∈ pointLeftIdeal p := by
  have hF : F = ∑ d ∈ F.coeff.support, AddMonoidAlgebra.single d (F.coeff d) := by
    change F = F.coeff.sum AddMonoidAlgebra.single
    ext d
    simp
  have hev : AddMonoidAlgebra.single 0 (AddMonoidAlgebra.commEval p F) =
      ∑ d ∈ F.coeff.support,
        AddMonoidAlgebra.single (0 : Fin n →₀ ℕ)
          (F.coeff d * AddMonoidAlgebra.commMonomialEval p hp d) := by
    rw [AddMonoidAlgebra.commEval_of_mem hp F, Finsupp.sum, single_zero_sum]
  have hsub : F - AddMonoidAlgebra.single 0 (AddMonoidAlgebra.commEval p F) =
      ∑ d ∈ F.coeff.support,
        (AddMonoidAlgebra.single d (F.coeff d) -
          AddMonoidAlgebra.single 0 (F.coeff d * AddMonoidAlgebra.commMonomialEval p hp d)) := by
    rw [hev]
    conv_lhs =>
      enter [1]
      rw [hF]
    rw [Finset.sum_sub_distrib]
  rw [hsub]
  refine (pointLeftIdeal p).sum_mem fun d _ ↦ ?_
  have hterm : AddMonoidAlgebra.single d (F.coeff d) -
      AddMonoidAlgebra.single 0 (F.coeff d * AddMonoidAlgebra.commMonomialEval p hp d) =
      AddMonoidAlgebra.single 0 (F.coeff d) *
        (AddMonoidAlgebra.single d 1 -
          AddMonoidAlgebra.single 0 (AddMonoidAlgebra.commMonomialEval p hp d)) := by
    rw [mul_sub, AddMonoidAlgebra.single_zero_mul_single_one,
      AddMonoidAlgebra.single_mul_single, zero_add]
  rw [hterm]
  exact (pointLeftIdeal p).mul_mem_left _ (single_one_sub_commMonomialEval_mem_pointLeftIdeal hp d)

/-- **Unique remainder characterization of evaluation over division rings**: for every commuting
point `p ∈ K^n_c` and polynomial `F ∈ K[x₁, …, xₙ]`, `commEval p F` is the unique element `c ∈ K`
such that `F - c ∈ ∑_{m=1}^n K[x₁, …, xₙ](x_m - a_m)`. -/
theorem existsUnique_eval_sub_mem_pointLeftIdeal {K : Type*} [DivisionRing K] {n : ℕ}
    {p : Fin n → K} (hp : p ∈ AddMonoidAlgebra.commPointSet K (Fin n))
    (F : AddMonoidAlgebra K (Fin n →₀ ℕ)) :
    ∃! c : K, F - AddMonoidAlgebra.single 0 c ∈ pointLeftIdeal p := by
  refine ⟨AddMonoidAlgebra.commEval p F, commEval_sub_mem_pointLeftIdeal hp F, fun c hc ↦ ?_⟩
  have h0 := commEval_eq_zero_of_mem_pointLeftIdeal hp hc
  rw [AddMonoidAlgebra.commEval_sub, AddMonoidAlgebra.commEval_single_zero hp, sub_eq_zero] at h0
  exact h0.symm

/-- Coordinatewise conjugation `b p b⁻¹ = (b a₁ b⁻¹, …, b aₙ b⁻¹)` preserves the commuting point
locus `K^n_c` and has inverse conjugation by `b⁻¹` for every `b ∈ K \ {0}`. -/
theorem commConj_mem_commPointSet_of_ne_zero {K : Type*} [DivisionRing K] {n : ℕ}
    {p : Fin n → K} (hp : p ∈ AddMonoidAlgebra.commPointSet K (Fin n)) {b : K} (hb : b ≠ 0) :
    AddMonoidAlgebra.commConj p b ∈ AddMonoidAlgebra.commPointSet K (Fin n) ∧
      AddMonoidAlgebra.commConj (AddMonoidAlgebra.commConj p b) b⁻¹ = p := by
  refine ⟨AddMonoidAlgebra.commConj_mem_commPointSet hp b, funext fun m ↦ ?_⟩
  simp only [AddMonoidAlgebra.commConj_apply, inv_inv]
  calc
    b⁻¹ * (b * p m * b⁻¹) * b = (b⁻¹ * b) * p m * (b⁻¹ * b) := by
      simp only [mul_assoc]
    _ = p m := by
      rw [inv_mul_cancel₀ hb, one_mul, mul_one]

/-- **Twisted product formula over division rings (case form)**: for every commuting point
`p ∈ K^n_c` and polynomials `F, G ∈ K[x₁, …, xₙ]`, `(FG)(p) = 0` when `G(p) = 0`, and
`(FG)(p) = F(G(p) p G(p)⁻¹) * G(p)` when `G(p) ≠ 0`. -/
theorem commEval_mul_cases {K : Type*} [DivisionRing K] {n : ℕ} {p : Fin n → K}
    (hp : p ∈ AddMonoidAlgebra.commPointSet K (Fin n))
    (F G : AddMonoidAlgebra K (Fin n →₀ ℕ)) :
    (AddMonoidAlgebra.commEval p G = 0 → AddMonoidAlgebra.commEval p (F * G) = 0) ∧
      (AddMonoidAlgebra.commEval p G ≠ 0 →
        AddMonoidAlgebra.commEval p (F * G) =
          AddMonoidAlgebra.commEval
            (AddMonoidAlgebra.commConj p (AddMonoidAlgebra.commEval p G)) F *
              AddMonoidAlgebra.commEval p G) :=
  ⟨fun hG ↦ AddMonoidAlgebra.commEval_mul_eq_zero_of_eq_zero hp F hG,
   fun hG ↦ AddMonoidAlgebra.commEval_mul_of_ne_zero hp F hG⟩

/-- **Twisted product formula over division rings (`ite` form)**: for every commuting point
`p ∈ K^n_c` and polynomials `F, G ∈ K[x₁, …, xₙ]`,
`(FG)(p) = if G(p) = 0 then 0 else F(G(p) p G(p)⁻¹) * G(p)`. -/
theorem commEval_mul_product_formula {K : Type*} [DivisionRing K] [DecidableEq K] {n : ℕ}
    {p : Fin n → K} (hp : p ∈ AddMonoidAlgebra.commPointSet K (Fin n))
    (F G : AddMonoidAlgebra K (Fin n →₀ ℕ)) :
    AddMonoidAlgebra.commEval p (F * G) =
      if AddMonoidAlgebra.commEval p G = 0 then 0
      else AddMonoidAlgebra.commEval
        (AddMonoidAlgebra.commConj p (AddMonoidAlgebra.commEval p G)) F *
          AddMonoidAlgebra.commEval p G :=
  AddMonoidAlgebra.commEval_mul hp F G

/-- **Constant-polynomial counterexample refuting `(FG)(p) = F(G(p) p G(p)⁻¹)` without the right
factor `G(p)`**: in `ℍ[x₁]` at `p = (0) ∈ ℍ¹_c`, taking `F = 1` and `G = 2` gives `G(p) = 2 ≠ 0`
and `(FG)(p) = 2 ≠ 1 = F(G(p) p G(p)⁻¹)`. -/
theorem product_formula_printed_counterexample_const :
    let p : Fin 1 → ℍ[ℝ] := fun _ ↦ 0
    let F : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) := 1
    let G : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) := AddMonoidAlgebra.single 0 (2 : ℍ[ℝ])
    p ∈ AddMonoidAlgebra.commPointSet ℍ[ℝ] (Fin 1) ∧
      AddMonoidAlgebra.commEval p G ≠ 0 ∧
      AddMonoidAlgebra.commEval p (F * G) ≠
        AddMonoidAlgebra.commEval
          (AddMonoidAlgebra.commConj p (AddMonoidAlgebra.commEval p G)) F := by
  dsimp only
  let p : Fin 1 → ℍ[ℝ] := fun _ ↦ 0
  have hp : p ∈ AddMonoidAlgebra.commPointSet ℍ[ℝ] (Fin 1) := fun _ _ ↦ rfl
  let F : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) := 1
  let G : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) := AddMonoidAlgebra.single 0 (2 : ℍ[ℝ])
  have hG : AddMonoidAlgebra.commEval p G = 2 := AddMonoidAlgebra.commEval_single_zero hp 2
  have h2_eq : (2 : ℍ[ℝ]) = (1 : ℍ[ℝ]) + 1 := one_add_one_eq_two.symm
  have h2ne0 : (2 : ℍ[ℝ]) ≠ 0 := by
    intro h
    rw [h2_eq] at h
    have hre := congrArg QuaternionAlgebra.re h
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_one, QuaternionAlgebra.re_zero] at hre
    norm_num at hre
  refine ⟨hp, ?_, ?_⟩
  · change AddMonoidAlgebra.commEval p G ≠ 0
    rw [hG]
    exact h2ne0
  · change AddMonoidAlgebra.commEval p (F * G) ≠
      AddMonoidAlgebra.commEval (AddMonoidAlgebra.commConj p (AddMonoidAlgebra.commEval p G)) F
    have hFG : AddMonoidAlgebra.commEval p (F * G) = 2 := by
      change AddMonoidAlgebra.commEval p (1 * G) = 2
      rw [one_mul, hG]
    have hconj : AddMonoidAlgebra.commConj p 2 ∈ AddMonoidAlgebra.commPointSet ℍ[ℝ] (Fin 1) :=
      AddMonoidAlgebra.commConj_mem_commPointSet hp 2
    rw [hFG, hG, AddMonoidAlgebra.commEval_one hconj]
    intro h
    rw [h2_eq] at h
    have hre := congrArg QuaternionAlgebra.re h
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_one] at hre
    norm_num at hre

/-- **Linear-polynomial counterexample refuting `(FG)(p) = F(G(p) p G(p)⁻¹)` without the right
factor `G(p)`**: in `ℍ[x₁]` at `p = (i) ∈ ℍ¹_c`, taking `F = x₁` and `G = i` gives `G(p) = i ≠ 0`
and `(FG)(p) = -1 ≠ i = F(G(p) p G(p)⁻¹)`. -/
theorem product_formula_printed_counterexample_linear :
    let p : Fin 1 → ℍ[ℝ] := fun _ ↦ Quaternion.basisI ℝ
    let F : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) := AddMonoidAlgebra.centralX ℍ[ℝ] 0
    let G : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) :=
      AddMonoidAlgebra.single 0 (Quaternion.basisI ℝ)
    p ∈ AddMonoidAlgebra.commPointSet ℍ[ℝ] (Fin 1) ∧
      AddMonoidAlgebra.commEval p G ≠ 0 ∧
      AddMonoidAlgebra.commEval p (F * G) ≠
        AddMonoidAlgebra.commEval
          (AddMonoidAlgebra.commConj p (AddMonoidAlgebra.commEval p G)) F := by
  dsimp only
  let p : Fin 1 → ℍ[ℝ] := fun _ ↦ Quaternion.basisI ℝ
  have hp : p ∈ AddMonoidAlgebra.commPointSet ℍ[ℝ] (Fin 1) := fun _ _ ↦ rfl
  let F : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) := AddMonoidAlgebra.centralX ℍ[ℝ] 0
  let G : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ) :=
    AddMonoidAlgebra.single 0 (Quaternion.basisI ℝ)
  have hi0 : Quaternion.basisI ℝ ≠ 0 := Quaternion.isPureRootNegOne_basisI.ne_zero
  have hG : AddMonoidAlgebra.commEval p G = Quaternion.basisI ℝ :=
    AddMonoidAlgebra.commEval_single_zero hp _
  refine ⟨hp, ?_, ?_⟩
  · change AddMonoidAlgebra.commEval p G ≠ 0
    rw [hG]
    exact hi0
  · change AddMonoidAlgebra.commEval p (F * G) ≠
      AddMonoidAlgebra.commEval (AddMonoidAlgebra.commConj p (AddMonoidAlgebra.commEval p G)) F
    have hG0 : AddMonoidAlgebra.commEval p G ≠ 0 := by rw [hG]; exact hi0
    have hconj_eq : AddMonoidAlgebra.commConj p (Quaternion.basisI ℝ) = p :=
      AddMonoidAlgebra.commConj_eq_self_of_commute hi0 fun _ ↦ rfl
    rw [AddMonoidAlgebra.commEval_mul_of_ne_zero hp F hG0, hG, hconj_eq,
      AddMonoidAlgebra.commEval_centralX hp 0, show p 0 = Quaternion.basisI ℝ from rfl,
      Quaternion.basisI_mul_basisI]
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp at hre

/-- Explicit refutation of the printed nonzero branch of Equation `(2.1)` over `ℍ[x₁]`:
`(FG)(p) = F(G(p) p G(p)⁻¹)` fails for some `p ∈ ℍ¹_c` and `F, G ∈ ℍ[x₁]` with `G(p) ≠ 0`. -/
theorem not_product_formula_printed_quaternion :
    ¬ ∀ (p : Fin 1 → ℍ[ℝ]),
      p ∈ AddMonoidAlgebra.commPointSet ℍ[ℝ] (Fin 1) →
      ∀ (F G : AddMonoidAlgebra ℍ[ℝ] (Fin 1 →₀ ℕ)),
        AddMonoidAlgebra.commEval p G ≠ 0 →
          AddMonoidAlgebra.commEval p (F * G) =
            AddMonoidAlgebra.commEval
              (AddMonoidAlgebra.commConj p (AddMonoidAlgebra.commEval p G)) F := by
  intro hall
  obtain ⟨hp, hG, hne⟩ := product_formula_printed_counterexample_const
  exact hne (hall (fun _ ↦ 0) hp 1 (AddMonoidAlgebra.single 0 (2 : ℍ[ℝ])) hG)

/-- Explicit refutation of the printed nonzero branch of Equation `(2.1)` over arbitrary division
rings: `(FG)(p) = F(G(p) p G(p)⁻¹)` does not hold universally when `G(p) ≠ 0`. -/
theorem not_product_formula_printed :
    ¬ ∀ (K : Type) [DivisionRing K] (n : ℕ) (p : Fin n → K),
      p ∈ AddMonoidAlgebra.commPointSet K (Fin n) →
      ∀ (F G : AddMonoidAlgebra K (Fin n →₀ ℕ)),
        AddMonoidAlgebra.commEval p G ≠ 0 →
          AddMonoidAlgebra.commEval p (F * G) =
            AddMonoidAlgebra.commEval
              (AddMonoidAlgebra.commConj p (AddMonoidAlgebra.commEval p G)) F := by
  intro hall
  exact not_product_formula_printed_quaternion (hall ℍ[ℝ] 1)

end DivisionRingEvaluation

/-! ### Subsection 2.2: Zero Locus, Vanishing Left Ideal, and Weak Nullstellensatz over `ℍ` -/

section WeakQuaternionicNullstellensatz

/-- Consequence of the product formula: if `G` vanishes on a subset `A ⊆ K^n_c`, then `H * G`
vanishes on `A` for every `H ∈ K[x₁, …, xₙ]`, showing that `ℐ(A)` is closed under left
multiplication. -/
theorem commEval_mul_eq_zero_of_vanishes_on {K : Type*} [DivisionRing K] {n : ℕ}
    {A : Set (Fin n → K)} (hA : A ⊆ AddMonoidAlgebra.commPointSet K (Fin n))
    {G : AddMonoidAlgebra K (Fin n →₀ ℕ)}
    (hG : ∀ p ∈ A, AddMonoidAlgebra.commEval p G = 0)
    (H : AddMonoidAlgebra K (Fin n →₀ ℕ)) :
    ∀ p ∈ A, AddMonoidAlgebra.commEval p (H * G) = 0 :=
  fun p hpA ↦ (commEval_mul_cases (hA hpA) H G).1 (hG p hpA)

/-- For any subset `A ⊆ R^σ_c`, membership in `AddMonoidAlgebra.commVanishingIdeal A` coincides
with pointwise vanishing on `A`. -/
theorem mem_commVanishingIdeal_of_subset {R σ : Type*} [Ring R] {A : Set (σ → R)}
    (hA : A ⊆ AddMonoidAlgebra.commPointSet R σ) {F : AddMonoidAlgebra R (σ →₀ ℕ)} :
    F ∈ AddMonoidAlgebra.commVanishingIdeal A ↔
      ∀ p ∈ A, AddMonoidAlgebra.commEval p F = 0 := by
  rw [AddMonoidAlgebra.mem_commVanishingIdeal_iff]
  exact ⟨fun h p hp ↦ h p hp (hA hp), fun h p hp _ ↦ h p hp⟩

/-- Membership in `commVanishingIdeal (commZeroLocus R S)` is pointwise vanishing on
`commZeroLocus R S`. -/
theorem mem_commVanishingIdeal_commZeroLocus_iff {R σ : Type*} [Ring R]
    (S : Set (AddMonoidAlgebra R (σ →₀ ℕ))) {F : AddMonoidAlgebra R (σ →₀ ℕ)} :
    F ∈ AddMonoidAlgebra.commVanishingIdeal (AddMonoidAlgebra.commZeroLocus R S) ↔
      ∀ p ∈ AddMonoidAlgebra.commZeroLocus R S, AddMonoidAlgebra.commEval p F = 0 :=
  mem_commVanishingIdeal_of_subset (AddMonoidAlgebra.commZeroLocus_subset_commPointSet S)

/-- **Weak Nullstellensatz over quaternions**: for every left ideal `I` of `ℍ[x₁, …, xₙ]`, the
zero locus `𝒱(I) ⊆ ℍ^n_c` is empty if and only if `I = ℍ[x₁, …, xₙ]`. -/
theorem weak_nullstellensatz_quaternions {n : ℕ}
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ))) :
    AddMonoidAlgebra.commZeroLocus ℍ[ℝ] (I : Set (AddMonoidAlgebra ℍ[ℝ] (Fin n →₀ ℕ))) = ∅ ↔
      I = ⊤ :=
  AddMonoidAlgebra.commZeroLocus_eq_empty_iff_eq_top_quaternion I

/-- Polymorphic finite-index form of `weak_nullstellensatz_quaternions` for any `[Finite σ]`. -/
theorem weak_nullstellensatz_quaternions_finite {σ : Type*} [Finite σ]
    (I : Ideal (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) :
    AddMonoidAlgebra.commZeroLocus ℍ[ℝ] (I : Set (AddMonoidAlgebra ℍ[ℝ] (σ →₀ ℕ))) = ∅ ↔
      I = ⊤ :=
  AddMonoidAlgebra.commZeroLocus_eq_empty_iff_eq_top_quaternion I

end WeakQuaternionicNullstellensatz

end Papers.arxiv_2312_10799
