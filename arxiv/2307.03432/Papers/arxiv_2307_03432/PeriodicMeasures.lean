module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Rozikov, R. Khakimov, M. T.
   Makhammadaliev, "Gibbs measures for a Hard-Core model with a countable set of states",
   arXiv:2307.03432, https://arxiv.org/abs/2307.03432. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03432.BoundaryLawMeasure
public import Papers.arxiv_2307_03432.Periodicity
public import Papers.arxiv_2307_03432.SShapedKesten

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Periodic Gibbs Measures on Cayley Trees

Formalizes the analysis and classification of $2$-periodic tree Gibbs measures for the
countable-state Hard-Core ($\mathrm{wand}$) model on a Cayley tree of order $k \ge 2$ with spin
periods $q = 2$ and $q = 4$, under standard Lean axioms.

## Main declarations

* `q2Map`, `q2Composite`, `q2Delta`, `q2System`, `remark5_q2Map_mapsTo`,
  `q2Delta_properties`, `isSShaped_q2Composite`, `proposition2_q2_solutions`,
  `theorem3_q2_periodic_classification`, `theorem3_q2_gibbs_measures`: $q = 2$ phase transition
  and measure-level classification.
* `q4GeneralSystem`, `q4System`, `lemma5_q4_symmetry`, `quadOperatorW`,
  `invariantSetI1`–`invariantSetI4`, `lemma6_invariant_sets`, `remark6_I1_I2_to_TI`:
  $q = 4$ operator $W$, symmetries, and subspaces.
* `q4I3System`, `proposition3_I3_unique`, `q4I4Map`, `q4I4Composite`, `q4I4AuxR`, `q4I4System`,
  `proposition4_I4_solutions`, `theorem4_q4_periodic_classification`,
  `theorem4_q4_gibbs_measures`: $I_3$ uniqueness and $I_4$ phase transition at
  $\lambda_{cr}^{(3)}(k, \gamma)$.

## Source correspondence

* Section 3 (`RKhM-jezl-eng.tex`, Remark 5, Proposition 2, Theorem 3, Lemmas 5–6, Remark 6,
  Propositions 3–4, Theorem 4, lines 461–722).
-/

public section

namespace Papers.arxiv_2307_03432

open Set Filter Topology

/-! ### Case q = 2: Two-Periodic Boundary Laws and Phase Transition -/

/-- The one-dimensional map $f(x) = \lambda \left(\frac{2 + x}{2x}\right)^k$ for $q = 2$. -/
noncomputable def q2Map (k : ℕ) (lam x : ℝ) : ℝ := lam * ((2 + x) / (2 * x)) ^ k
/-- Unfolding lemma for `q2Map`. -/
theorem q2Map_def (k : ℕ) (lam : ℝ) :
    q2Map k lam = fun x : ℝ ↦ lam * ((2 + x) / (2 * x)) ^ k := by rfl
/-- Evaluation of `q2Map`. -/
@[simp, grind =] theorem q2Map_apply (k : ℕ) (lam x : ℝ) :
    q2Map k lam x = lam * ((2 + x) / (2 * x)) ^ k := by rfl

/-- Smooth extension to $[0, \infty)$ of $h = f \circ f$ for $q = 2$ with $h(0) = \lambda / 2^k$. -/
noncomputable def q2Composite (k : ℕ) (lam x : ℝ) : ℝ :=
  lam * (1 / 2 + 1 / lam * (2 * x / (2 + x)) ^ k) ^ k
/-- Unfolding lemma for `q2Composite`. -/
theorem q2Composite_def (k : ℕ) (lam : ℝ) :
    q2Composite k lam = fun x : ℝ ↦ lam * (1 / 2 + 1 / lam * (2 * x / (2 + x)) ^ k) ^ k := by rfl
/-- Evaluation of `q2Composite`. -/
@[simp, grind =] theorem q2Composite_apply (k : ℕ) (lam x : ℝ) :
    q2Composite k lam x = lam * (1 / 2 + 1 / lam * (2 * x / (2 + x)) ^ k) ^ k := by rfl

/-- For $x > 0$ and $\lambda > 0$, `q2Composite k lam x` equals `q2Map k lam (q2Map k lam x)`. -/
theorem q2Composite_eq_comp_of_pos {k : ℕ} {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    q2Composite k lam x = q2Map k lam (q2Map k lam x) := by
  have heq : q2Composite k lam x = paramComp k lam 2 x := by
    rw [q2Composite_apply, paramComp_apply]; congr 2; ring
  rw [heq, paramComp_eq_comp_of_pos hlam (by norm_num) hx, paramMap_apply, paramMap_apply,
    q2Map_apply, q2Map_apply]

/-- Auxiliary function $\delta(x) = \frac{\lambda}{2}\left(\frac{2+x}{2x}\right)^k (k - x - 1) +
k^2 - x - 1$ governing the sign of $h''(x)$ in the $q = 2$ case. -/
noncomputable def q2Delta (k : ℕ) (lam x : ℝ) : ℝ :=
  lam / 2 * ((2 + x) / (2 * x)) ^ k * ((k : ℝ) - x - 1) + ((k : ℝ) ^ 2 - x - 1)
/-- Unfolding lemma for `q2Delta`. -/
theorem q2Delta_def (k : ℕ) (lam : ℝ) :
    q2Delta k lam = fun x : ℝ ↦
      lam / 2 * ((2 + x) / (2 * x)) ^ k * ((k : ℝ) - x - 1) + ((k : ℝ) ^ 2 - x - 1) := by rfl
/-- Evaluation of `q2Delta`. -/
@[simp, grind =] theorem q2Delta_apply (k : ℕ) (lam x : ℝ) :
    q2Delta k lam x =
      lam / 2 * ((2 + x) / (2 * x)) ^ k * ((k : ℝ) - x - 1) + ((k : ℝ) ^ 2 - x - 1) := by rfl

/-- Positive two-variable system $a = f(c)$, $c = f(a)$ for $2$-periodic boundary laws ($q = 2$). -/
def q2System (k : ℕ) (lam a c : ℝ) : Prop :=
  0 < a ∧ 0 < c ∧ a = q2Map k lam c ∧ c = q2Map k lam a
/-- Characterization of `q2System`. -/
@[simp, grind =] theorem q2System_iff (k : ℕ) (lam a c : ℝ) :
    q2System k lam a c ↔ 0 < a ∧ 0 < c ∧ a = q2Map k lam c ∧ c = q2Map k lam a := by rfl

/-- The map $f(x) = \lambda \left(\frac{2 + x}{2x}\right)^k$ is strictly decreasing on $(0, \infty)$
and maps $[\alpha, \beta]$ into $[\alpha, \beta]$ for $\alpha = \lambda / 2^k$ and
$\beta = \lambda (2^k / \lambda + 1 / 2)^k$. -/
theorem remark5_q2Map_mapsTo {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    let α := lam / 2 ^ k; let β := lam * (2 ^ k / lam + 1 / 2) ^ k
    StrictAntiOn (q2Map k lam) (Ioi 0) ∧ MapsTo (q2Map k lam) (Icc α β) (Icc α β) := by
  intro α β
  have hmap_eq : q2Map k lam = paramMap k lam 2 := by rw [q2Map_def, paramMap_def]
  obtain ⟨_, _, _, hmaps, _⟩ := paramMap_mapsTo_Icc hk hlam (c := 2) (by norm_num)
  have hβ_eq : lam * (2 ^ (k - 1) * 2 / lam + 1 / 2) ^ k = β := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; dsimp [β]; rw [← pow_succ]
  rw [hβ_eq] at hmaps
  rw [hmap_eq]
  exact ⟨strictAntiOn_paramMap hk hlam (by norm_num), hmaps⟩

/-- Derivative formula, boundary signs $\delta(1) > 0$ and $\delta(k^2) < 0$, and strict
decreasingness of $\delta$ on $(0, \infty)$ for $k \ge 2$ and $\lambda > 0$. -/
theorem q2Delta_properties {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    (∀ x > 0, deriv (q2Delta k lam) x =
      -q2Map k lam x / (2 * x ^ 2 + 4 * x) *
        (x ^ 2 - 2 * ((k : ℝ) - 1) * x + 2 * (k : ℝ) * ((k : ℝ) - 1)) - 1) ∧
    StrictAntiOn (q2Delta k lam) (Ioi 0) ∧
    0 < q2Delta k lam 1 ∧ q2Delta k lam ((k : ℝ) ^ 2) < 0 := by
  have hk1 : 1 ≤ k := by omega
  have hk_ge : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have hrel : q2Delta k lam = fun x ↦ (1 / 4 : ℝ) * paramAux k lam 2 x := by
    ext x; rw [q2Delta_apply, paramAux_apply, paramMap_apply]; ring
  refine ⟨fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · have hd0 := (hasDerivAt_paramAux hk1 (lam := lam) (c := 2) (by norm_num) hx).const_mul (1 / 4)
    rw [hrel, hd0.deriv, paramMap_apply, q2Map_apply]
    have hx_ne : x ^ 2 + 2 * x ≠ 0 := ne_of_gt (by positivity)
    have hx2_ne : 2 * x ^ 2 + 4 * x ≠ 0 := ne_of_gt (by positivity)
    field_simp; ring
  · rw [hrel]; intro u hu v hv huv
    linarith [strictAntiOn_paramAux hk hlam (c := 2) (by norm_num) hu hv huv]
  · rw [q2Delta_apply]
    have hterm1 : 0 ≤ lam / 2 * ((2 + (1 : ℝ)) / (2 * 1)) ^ k * ((k : ℝ) - 1 - 1) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  · rw [q2Delta_apply]
    have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    rw [show lam / 2 * ((2 + (k : ℝ) ^ 2) / (2 * (k : ℝ) ^ 2)) ^ k * ((k : ℝ) - (k : ℝ) ^ 2 - 1) +
        ((k : ℝ) ^ 2 - (k : ℝ) ^ 2 - 1) =
        -(lam / 2 * ((2 + (k : ℝ) ^ 2) / (2 * (k : ℝ) ^ 2)) ^ k *
          ((k : ℝ) ^ 2 - (k : ℝ) + 1)) - 1 by ring]
    have hk_quad : 0 < (k : ℝ) ^ 2 - (k : ℝ) + 1 := by nlinarith
    have hprod : 0 < lam / 2 * ((2 + (k : ℝ) ^ 2) / (2 * (k : ℝ) ^ 2)) ^ k *
        ((k : ℝ) ^ 2 - (k : ℝ) + 1) := by positivity
    linarith

/-- For $k \ge 2$ and $\lambda > 0$, `q2Composite k lam` is $S$-shaped on $[0, \infty)$. -/
theorem isSShaped_q2Composite {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    IsSShaped (q2Composite k lam) := by
  have heq : q2Composite k lam = paramComp k lam 2 := by
    ext x; rw [q2Composite_apply, paramComp_apply]; congr 2; ring
  rw [heq]; exact isSShaped_paramComp hk hlam (by norm_num)

/-- Complete solution classification for the $q = 2$ system $a = f(c)$, $c = f(a)$: for
$\lambda \ge \lambda_{cr}^{(2)}(k)$ there is a unique positive solution $(a^*, a^*)$, whereas for
$0 < \lambda < \lambda_{cr}^{(2)}(k)$ there are three positive solutions
$(a^*, a^*)$, $(a_1, a_2)$, and $(a_2, a_1)$ with $0 < a_1 < a^* < a_2$. -/
theorem proposition2_q2_solutions {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    ∃! aStar : ℝ, 0 < aStar ∧ q2Map k lam aStar = aStar ∧
      ((lambdaCr2 k ≤ lam → ∀ a c : ℝ, q2System k lam a c ↔ a = aStar ∧ c = aStar) ∧
        (lam < lambdaCr2 k → ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < aStar ∧ aStar < a₂ ∧
          q2System k lam a₁ a₂ ∧ ∀ a c : ℝ, q2System k lam a c ↔
            (a = aStar ∧ c = aStar) ∨ (a = a₁ ∧ c = a₂) ∨ (a = a₂ ∧ c = a₁))) := by
  have hcrit_eq : paramCrit k 2 = lambdaCr2 k := by
    rw [lambdaCr2_def, paramCrit_apply, pow_succ 2 k]
  have hmap_eq : q2Map k lam = paramMap k lam 2 := by rw [q2Map_def, paramMap_def]
  obtain ⟨aStar, ⟨haStar_pos, haStar_fix, haStar_uniq⟩, hge, hlt⟩ :=
    paramSystem_classification hk hlam (c := 2) (by norm_num)
  rw [hcrit_eq] at hge hlt
  simp only [q2System_iff, hmap_eq]
  refine ⟨aStar, ⟨haStar_pos, haStar_fix, hge, fun hlt_lam ↦ ?_⟩,
    fun y hy ↦ haStar_uniq y hy.1 hy.2.1⟩
  obtain ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, h12, h21, hiff⟩ := hlt hlt_lam
  exact ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, ⟨ha₁_pos, lt_trans haStar_pos ha₂_gt, h12, h21⟩, hiff⟩

private lemma q2Seq_add_two (a : ℝ) (i : ℤ) : q2Seq a (i + (2 : ℕ)) = q2Seq a i := by
  rw [q2Seq_apply, q2Seq_apply]
  exact if_congr ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩ rfl rfl

private lemma isSpinPeriodic_two_q2Seq (a : ℝ) : IsSpinPeriodic 2 (q2Seq a) := by
  rw [isSpinPeriodic_iff]; exact ⟨by decide, q2Seq_add_two a⟩

/-- Equivalence between $2$-periodic normalized $2$-periodic tree boundary laws for `q2Activity lam`
and positive solutions $(a, c)$ of `q2System k lam a c`. -/
theorem q2_boundaryLaw_iff_q2System {k : ℕ} {lam : ℝ} (_hlam : 0 < lam) (z zt : ℤ → ℝ) :
    (IsTwoPeriodicTreeBoundaryLaw k (q2Activity lam) z zt ∧ IsPairSpinPeriodic 2 z zt) ↔
      ∃ a c : ℝ, q2System k lam a c ∧ z = q2Seq a ∧ zt = q2Seq c := by
  constructor
  · rintro ⟨hz, hper⟩
    have hform := hz.two_periodic_form hper
    rw [isTwoPeriodicTreeBoundaryLaw_def, isTwoPeriodicTreeSolution_def] at hz
    have hseq : ∀ f : ℤ → ℝ, (∀ i : ℤ, f (2 * i) = 1 ∧ f (2 * i + 1) = f 1) →
        f = q2Seq (f 1) := fun f hf ↦ by
      ext j; rcases Int.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hev : Even (2 * i) := even_two_mul i
        rw [show i + i = 2 * i by ring]; simp only [q2Seq_apply, hev, ↓reduceIte, (hf i).1]
      · have hodd : ¬ Even (2 * i + 1) := by rintro ⟨m, hm⟩; omega
        simp only [q2Seq_apply, hodd, ↓reduceIte, (hf i).2]
    have hz_eq := hseq z fun i ↦ ⟨(hform i).1, (hform i).2.1⟩
    have hzt_eq := hseq zt fun i ↦ ⟨(hform i).2.2.1, (hform i).2.2.2⟩
    obtain ⟨hodd1, hodd2, _, _⟩ := hz.1.2.2 0; rw [hz_eq, hzt_eq] at hodd1 hodd2
    simp only [mul_zero, zero_add, q2Seq_apply, q2Activity_apply, Even.zero,
      show Even (2 : ℤ) by decide, show ¬ Even (1 : ℤ) by decide, show ¬ Even (-1 : ℤ) by decide,
      ↓reduceIte] at hodd1 hodd2
    exact ⟨z 1, zt 1, ⟨hz.1.1 1, hz.1.2.1 1, by rw [q2Map_apply]; convert hodd1 using 3; ring,
      by rw [q2Map_apply]; convert hodd2 using 3; ring⟩, hz_eq, hzt_eq⟩
  · rintro ⟨a, c, ⟨ha_pos, hc_pos, hac, hca⟩, rfl, rfl⟩
    rw [isTwoPeriodicTreeBoundaryLaw_def, isTwoPeriodicTreeSolution_def, isPairSpinPeriodic_iff]
    refine ⟨⟨⟨fun j ↦ by rw [q2Seq_apply]; split_ifs <;> positivity,
      fun j ↦ by rw [q2Seq_apply]; split_ifs <;> positivity, fun i ↦ ?_⟩,
      by simp, by simp, by simp⟩, ⟨by decide, fun i ↦ ⟨q2Seq_add_two a i, q2Seq_add_two c i⟩⟩⟩
    simp only [q2Seq_apply, q2Activity_apply, even_two_mul i, show Even (2 * i + 2) from
      ⟨i + 1, by ring⟩, show ¬ Even (2 * i + 1) by rintro ⟨m, hm⟩; omega,
      show ¬ Even (2 * i - 1) by rintro ⟨m, hm⟩; omega, show ¬ Even (-1 : ℤ) by decide,
      show ¬ Even (1 : ℤ) by decide, ↓reduceIte]
    exact ⟨by rw [hac, q2Map_apply]; congr 2; ring, by rw [hca, q2Map_apply]; congr 2; ring,
      by rw [div_self (by linarith), one_pow, mul_one],
      by rw [div_self (by linarith), one_pow, mul_one]⟩

/-- On any Cayley tree `T` of order `k` rooted at `x₀`, the parity-alternating tree assignment
`fun x ↦ if Even (T.dist x₀ x) then z else zt` is injective in the pair `(z, zt)`. -/
theorem IsCayleyTree.twoPeriodicBoundaryLaw_injective {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {k : ℕ} (hT : IsCayleyTree T k) (x₀ : V) {z₁ zt₁ z₂ zt₂ : ℤ → ℝ} :
    (fun x ↦ if Even (T.dist x₀ x) then z₁ else zt₁) =
      (fun x ↦ if Even (T.dist x₀ x) then z₂ else zt₂) ↔ z₁ = z₂ ∧ zt₁ = zt₂ := by
  rw [isCayleyTree_def] at hT
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have h0 := congrFun heq x₀; simp only [SimpleGraph.dist_self, Even.zero, ↓reduceIte] at h0
  have hdeg : (T.neighborFinset x₀).card = k + 1 := hT.2 x₀
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.1 (by omega : 0 < (T.neighborFinset x₀).card)
  rw [SimpleGraph.mem_neighborFinset] at hx₁
  have hodd : ¬ Even (T.dist x₀ x₁) := (tree_adj_dist_parity hT.1 x₀ hx₁).2.1 (by simp)
  have h1 := congrFun heq x₁; simp only [hodd, ↓reduceIte] at h1
  exact ⟨h0, h1⟩

/-- Classification of $2$-periodic normalized $2$-periodic tree boundary laws for $k \ge 2$ and
$\lambda > 0$: unique translation-invariant non-normalisable $(A^*, A^*)$ for
$\lambda \ge \lambda_{cr}^{(2)}(k)$, and three non-normalisable solutions
$(A^*, A^*), (A_1, A_2), (A_2, A_1)$ for $0 < \lambda < \lambda_{cr}^{(2)}(k)$. -/
theorem theorem3_q2_periodic_classification {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) :
    ∃! aStar : ℝ, 0 < aStar ∧ q2Map k lam aStar = aStar ∧
      let AStar := q2Seq aStar
      IsTIBoundaryLaw k (q2Activity lam) AStar ∧ IsSpinPeriodic 2 AStar ∧ ¬ IsNormalisable AStar ∧
      ((lambdaCr2 k ≤ lam → ∀ z zt : ℤ → ℝ,
          (IsTwoPeriodicTreeBoundaryLaw k (q2Activity lam) z zt ∧ IsPairSpinPeriodic 2 z zt) ↔
            z = AStar ∧ zt = AStar) ∧
        (lam < lambdaCr2 k → ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < aStar ∧ aStar < a₂ ∧
          q2System k lam a₁ a₂ ∧
          let A₁ := q2Seq a₁; let A₂ := q2Seq a₂
          A₁ ≠ A₂ ∧ ¬ IsNormalisable A₁ ∧ ¬ IsNormalisable A₂ ∧ ∀ z zt : ℤ → ℝ,
            (IsTwoPeriodicTreeBoundaryLaw k (q2Activity lam) z zt ∧ IsPairSpinPeriodic 2 z zt) ↔
              (z = AStar ∧ zt = AStar) ∨ (z = A₁ ∧ zt = A₂) ∨ (z = A₂ ∧ zt = A₁))) := by
  obtain ⟨aStar, ⟨haStar_pos, haStar_fix, hge, hlt⟩, _⟩ := proposition2_q2_solutions hk hlam
  have hmap_eq : q2Map k lam = paramMap k lam 2 := by rw [q2Map_def, paramMap_def]
  obtain ⟨_, _, hfp_uniq⟩ :=
    existsUnique_fixedPoint_paramMap (by omega : 1 ≤ k) hlam (c := 2) (by norm_num)
  have haStar_uniq : ∀ y : ℝ, 0 < y → q2Map k lam y = y → y = aStar := fun y hy1 hy2 ↦
    (hfp_uniq y ⟨hy1, by rwa [← hmap_eq]⟩).trans
      (hfp_uniq aStar ⟨haStar_pos, by rwa [← hmap_eq]⟩).symm
  have hq2Seq_inj : Function.Injective q2Seq := fun u v huv ↦ by
    simpa [q2Seq_apply, show ¬ Even (1 : ℤ) by decide] using congrFun huv 1
  have hsys_star : q2System k lam aStar aStar :=
    ⟨haStar_pos, haStar_pos, haStar_fix.symm, haStar_fix.symm⟩
  have hbl := ((q2_boundaryLaw_iff_q2System hlam (q2Seq aStar) (q2Seq aStar)).2
    ⟨aStar, aStar, hsys_star, rfl, rfl⟩).1
  have hti_star : IsTIBoundaryLaw k (q2Activity lam) (q2Seq aStar) := by
    rw [isTIBoundaryLaw_def, isTISolution_def]
    rw [isTwoPeriodicTreeBoundaryLaw_def, isTwoPeriodicTreeSolution_def] at hbl
    exact ⟨⟨hbl.1.1, fun i ↦ ⟨(hbl.1.2.2 i).1, (hbl.1.2.2 i).2.2.1⟩⟩, hbl.2.1, hbl.2.2.2⟩
  have hper_star : IsSpinPeriodic 2 (q2Seq aStar) := isSpinPeriodic_two_q2Seq aStar
  refine ⟨aStar, ⟨haStar_pos, haStar_fix, hti_star, hper_star,
    not_isNormalisable_of_isSpinPeriodic hper_star (by simp), ?_, ?_⟩,
    fun y hy ↦ haStar_uniq y hy.1 hy.2.1⟩
  · intro hlam_ge z zt; rw [q2_boundaryLaw_iff_q2System hlam]
    refine ⟨fun ⟨a, c, hs, h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨aStar, aStar, hsys_star, h1, h2⟩⟩
    obtain ⟨rfl, rfl⟩ := (hge hlam_ge a c).1 hs; exact ⟨h1, h2⟩
  · intro hlam_lt
    obtain ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, hsys12, hiff⟩ := hlt hlam_lt
    refine ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, hsys12,
      fun hA ↦ ne_of_lt (lt_trans ha₁_lt ha₂_gt) (hq2Seq_inj hA),
      not_isNormalisable_of_isSpinPeriodic (isSpinPeriodic_two_q2Seq a₁) (by simp),
      not_isNormalisable_of_isSpinPeriodic (isSpinPeriodic_two_q2Seq a₂) (by simp), fun z zt ↦ ?_⟩
    rw [q2_boundaryLaw_iff_q2System hlam]
    refine ⟨fun ⟨a, c, hs, h1, h2⟩ ↦ ?_, ?_⟩
    · rcases (hiff a c).1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h1, h2]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨aStar, aStar, hsys_star, rfl, rfl⟩, ⟨a₁, a₂, hsys12, rfl, rfl⟩,
        ⟨a₂, a₁, ⟨hsys12.2.1, hsys12.1, hsys12.2.2.2, hsys12.2.2.1⟩, rfl, rfl⟩]

/-! ### Case q = 4: General System, Operator W, and Invariant Sets -/

private lemma q4Seq_eval (gamma a b : ℝ) :
    q4Seq gamma a b 0 = 1 ∧ q4Seq gamma a b 1 = a ∧ q4Seq gamma a b 2 = gamma ∧
      q4Seq gamma a b 3 = b ∧ q4Seq gamma a b (-1) = b := by
  simp [show (0 : ℤ) % 4 = 0 by decide, show (1 : ℤ) % 4 = 1 by decide,
    show (2 : ℤ) % 4 = 2 by decide, show (3 : ℤ) % 4 = 3 by decide,
    show (-1 : ℤ) % 4 = 3 by decide]
private lemma q4Seq_add_four (gamma a b : ℝ) (i : ℤ) :
    q4Seq gamma a b (i + (4 : ℕ)) = q4Seq gamma a b i := by
  rw [q4Seq_apply, q4Seq_apply, show (i + (4 : ℕ)) % 4 = i % 4 by omega]
private lemma isSpinPeriodic_four_q4Seq (gamma a b : ℝ) : IsSpinPeriodic 4 (q4Seq gamma a b) := by
  rw [isSpinPeriodic_iff]; exact ⟨by decide, q4Seq_add_four gamma a b⟩
private lemma eq_q4Seq_of_four_form {f : ℤ → ℝ} {gamma : ℝ}
    (hf : ∀ i : ℤ, f (4 * i) = 1 ∧ f (4 * i + 1) = f 1 ∧ f (4 * i + 2) = gamma ∧
      f (4 * i + 3) = f 3) : f = q4Seq gamma (f 1) (f 3) := by
  ext j
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with hc | hc | hc | hc
  · rw [q4Seq_apply, hc]; norm_num; rw [show j = 4 * (j / 4) by omega, (hf (j / 4)).1]
  · rw [q4Seq_apply, hc]; norm_num; rw [show j = 4 * (j / 4) + 1 by omega, (hf (j / 4)).2.1]
  · rw [q4Seq_apply, hc]; norm_num; rw [show j = 4 * (j / 4) + 2 by omega, (hf (j / 4)).2.2.1]
  · rw [q4Seq_apply, hc]; norm_num; rw [show j = 4 * (j / 4) + 3 by omega, (hf (j / 4)).2.2.2]

/-- General positive four-variable system for $4$-periodic boundary laws. -/
def q4GeneralSystem (k : ℕ) (l₁ l₂ l₃ a b c d : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a = l₁ * ((1 + l₂ + c) / (c + d)) ^ k ∧ b = l₃ * ((1 + l₂ + d) / (c + d)) ^ k ∧
    c = l₁ * ((1 + l₂ + a) / (a + b)) ^ k ∧ d = l₃ * ((1 + l₂ + b) / (a + b)) ^ k
/-- Characterization of `q4GeneralSystem`. -/
@[simp, grind =] theorem q4GeneralSystem_iff (k : ℕ) (l₁ l₂ l₃ a b c d : ℝ) :
    q4GeneralSystem k l₁ l₂ l₃ a b c d ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a = l₁ * ((1 + l₂ + c) / (c + d)) ^ k ∧ b = l₃ * ((1 + l₂ + d) / (c + d)) ^ k ∧
      c = l₁ * ((1 + l₂ + a) / (a + b)) ^ k ∧ d = l₃ * ((1 + l₂ + b) / (a + b)) ^ k := by rfl

/-- Equivalence between $4$-periodic normalized $2$-periodic tree boundary laws for
`q4GeneralActivity` and positive solutions $(a, b, c, d)$ of `q4GeneralSystem`. -/
theorem q4_general_boundaryLaw_iff {k : ℕ} {lam1 lam2 lam3 : ℝ}
    (hlam2 : 0 < lam2) (z zt : ℤ → ℝ) :
    (IsTwoPeriodicTreeBoundaryLaw k (q4GeneralActivity lam1 lam2 lam3) z zt ∧
        IsPairSpinPeriodic 4 z zt) ↔
      ∃ a b c d : ℝ, q4GeneralSystem k lam1 lam2 lam3 a b c d ∧
        z = q4Seq lam2 a b ∧ zt = q4Seq lam2 c d := by
  have hm0 : (0 : ℤ) % 4 = 0 := rfl; have hm1 : (1 : ℤ) % 4 = 1 := rfl
  have hm2 : (2 : ℤ) % 4 = 2 := rfl; have hm3 : (3 : ℤ) % 4 = 3 := rfl
  have hm4 : (4 : ℤ) % 4 = 0 := rfl; have hmm1 : (-1 : ℤ) % 4 = 3 := rfl
  constructor
  · rintro ⟨hz, hper⟩
    have hform := hz.four_periodic_form hper
    have hl2 : q4GeneralActivity lam1 lam2 lam3 2 = lam2 := by simp [hm2]
    have hz_eq : z = q4Seq lam2 (z 1) (z 3) := eq_q4Seq_of_four_form fun i ↦
      ⟨(hform i).1, (hform i).2.1, hl2 ▸ (hform i).2.2.1, (hform i).2.2.2.1⟩
    have hzt_eq : zt = q4Seq lam2 (zt 1) (zt 3) := eq_q4Seq_of_four_form fun i ↦
      ⟨(hform i).2.2.2.2.1, (hform i).2.2.2.2.2.1, hl2 ▸ (hform i).2.2.2.2.2.2.1,
        (hform i).2.2.2.2.2.2.2⟩
    rw [isTwoPeriodicTreeBoundaryLaw_def, isTwoPeriodicTreeSolution_def] at hz
    obtain ⟨heq0_z, heq0_zt, _, _⟩ := hz.1.2.2 0; obtain ⟨heq1_z, heq1_zt, _, _⟩ := hz.1.2.2 1
    rw [hz_eq, hzt_eq] at heq0_z heq0_zt heq1_z heq1_zt
    simp only [mul_zero, mul_one, zero_add, show (2 : ℤ) + 1 = 3 by ring,
      show (2 : ℤ) + 2 = 4 by ring, q4Seq_apply, q4GeneralActivity_apply, hm0, hm1, hm2, hm3, hm4,
      hmm1] at heq0_z heq0_zt heq1_z heq1_zt
    norm_num at heq0_z heq0_zt heq1_z heq1_zt
    exact ⟨z 1, z 3, zt 1, zt 3, ⟨hz.1.1 1, hz.1.1 3, hz.1.2.1 1, hz.1.2.1 3,
      by convert heq0_z using 3; ring, by convert heq1_z using 3; ring,
      by convert heq0_zt using 3; ring, by convert heq1_zt using 3; ring⟩, hz_eq, hzt_eq⟩
  · rintro ⟨a, b, c, d, ⟨ha, hb, hc, hd, heqa, heqb, heqc, heqd⟩, rfl, rfl⟩
    rw [isTwoPeriodicTreeBoundaryLaw_def, isTwoPeriodicTreeSolution_def, isPairSpinPeriodic_iff]
    have hpos_seq : ∀ x y : ℝ, 0 < x → 0 < y → ∀ j : ℤ, 0 < q4Seq lam2 x y j := by
      intro x y hx hy j; rw [q4Seq_apply]; split_ifs <;> positivity
    refine ⟨⟨⟨hpos_seq a b ha hb, hpos_seq c d hc hd, fun i ↦ ?_⟩, by simp [hm0], by simp [hm0],
      by simp [hm0]⟩, ⟨by decide, fun i ↦ ⟨q4Seq_add_four lam2 a b i, q4Seq_add_four lam2 c d i⟩⟩⟩
    rcases Int.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp only [q4Seq_apply, q4GeneralActivity_apply, show (2 * (m + m)) % 4 = 0 by omega,
        show (2 * (m + m) + 1) % 4 = 1 by omega, show (2 * (m + m) + 2) % 4 = 2 by omega,
        show (2 * (m + m) - 1) % 4 = 3 by omega, hmm1, hm1]; norm_num
      exact ⟨by rw [heqa]; congr 2; ring, by rw [heqc]; congr 2; ring,
        by rw [add_comm d c, div_self (by linarith), one_pow],
        by rw [add_comm b a, div_self (by linarith), one_pow]⟩
    · simp only [q4Seq_apply, q4GeneralActivity_apply, show (2 * (2 * m + 1)) % 4 = 2 by omega,
        show (2 * (2 * m + 1) + 1) % 4 = 3 by omega, show (2 * (2 * m + 1) + 2) % 4 = 0 by omega,
        show (2 * (2 * m + 1) - 1) % 4 = 1 by omega, hmm1, hm1]; norm_num
      exact ⟨by rw [heqb]; congr 2; ring, by rw [heqd]; congr 2; ring,
        by rw [add_comm d c, div_self (by linarith), one_pow, mul_one],
        by rw [add_comm b a, div_self (by linarith), one_pow, mul_one]⟩

/-- Symmetric positive four-variable system ($q = 4$, $\lambda_1 = \lambda_3 = \lambda$). -/
def q4System (k : ℕ) (lam gamma a b c d : ℝ) : Prop := q4GeneralSystem k lam gamma lam a b c d
/-- Characterization of `q4System`. -/
@[simp, grind =] theorem q4System_iff (k : ℕ) (lam g a b c d : ℝ) :
    q4System k lam g a b c d ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a = lam * ((1 + g + c) / (c + d)) ^ k ∧ b = lam * ((1 + g + d) / (c + d)) ^ k ∧
      c = lam * ((1 + g + a) / (a + b)) ^ k ∧ d = lam * ((1 + g + b) / (a + b)) ^ k := by rfl

/-- Equivalence between $4$-periodic normalized $2$-periodic tree boundary laws for
`q4Activity lam gamma` and positive solutions $(a, b, c, d)$ of `q4System`. -/
theorem q4_boundaryLaw_iff_q4System {k : ℕ} {lam gamma : ℝ} (hgamma : 0 < gamma) (z zt : ℤ → ℝ) :
    (IsTwoPeriodicTreeBoundaryLaw k (q4Activity lam gamma) z zt ∧ IsPairSpinPeriodic 4 z zt) ↔
      ∃ a b c d : ℝ, q4System k lam gamma a b c d ∧ z = q4Seq gamma a b ∧ zt = q4Seq gamma c d := by
  rw [q4Activity_eq_q4GeneralActivity]
  exact q4_general_boundaryLaw_iff hgamma z zt

/-- Symmetry relations for positive solutions of the $q = 4$ system:
(1) $a = b \iff c = d$, (2) $a = c \implies b = d$, and (3) $b = d \implies a = c$. -/
theorem lemma5_q4_symmetry {k : ℕ} {lam gamma a b c d : ℝ}
    (hlam : 0 < lam) (hgamma : 0 ≤ 1 + gamma) (hsys : q4System k lam gamma a b c d) :
    (a = b ↔ c = d) ∧ (a = c → b = d) ∧ (b = d → a = c) := by
  rw [q4System_iff] at hsys; obtain ⟨ha, hb, hc, hd, heqa, heqb, heqc, heqd⟩ := hsys
  have hcancel : 0 < k → ∀ {u v w : ℝ}, 0 < u → 0 < v → 0 < w →
      lam * ((1 + gamma + u) / (u + v)) ^ k = lam * ((1 + gamma + u) / (u + w)) ^ k → v = w := by
    intro hk_pos u v w hu hv hw h
    have hpow := mul_left_cancel₀ (ne_of_gt hlam) h
    have hfrac := (pow_left_inj₀ (by positivity) (by positivity) (Nat.ne_of_gt hk_pos)).1 hpow
    have h1 := (div_eq_div_iff (by linarith : u + v ≠ 0) (by linarith : u + w ≠ 0)).1 hfrac
    linarith [mul_left_cancel₀ (ne_of_gt (by linarith : 0 < 1 + gamma + u)) h1.symm]
  refine ⟨⟨fun hab ↦ by rw [heqc, heqd, hab], fun hcd ↦ by rw [heqa, heqb, hcd]⟩,
    fun hac ↦ ?_, fun hbd ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero, mul_one] at heqb heqd; rw [heqb, heqd]
    · refine hcancel hk_pos ha hb hd ?_
      calc lam * ((1 + gamma + a) / (a + b)) ^ k = c := heqc.symm
        _ = a := hac.symm
        _ = lam * ((1 + gamma + c) / (c + d)) ^ k := heqa
        _ = lam * ((1 + gamma + a) / (a + d)) ^ k := by rw [hac]
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [pow_zero, mul_one] at heqa heqc; rw [heqa, heqc]
    · refine hcancel hk_pos hb ha hc ?_
      calc lam * ((1 + gamma + b) / (b + a)) ^ k = d := by rw [add_comm b a, ← heqd]
        _ = b := hbd.symm
        _ = lam * ((1 + gamma + d) / (c + d)) ^ k := heqb
        _ = lam * ((1 + gamma + b) / (b + c)) ^ k := by rw [← hbd, add_comm c b]

/-- Four-dimensional operator $W : \mathbb{R}^4 \to \mathbb{R}^4$ for `q4System`. -/
noncomputable def quadOperatorW (k : ℕ) (lam gamma : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (a, b, c, d) := x
  (lam * ((1 + gamma + c) / (c + d)) ^ k, lam * ((1 + gamma + d) / (c + d)) ^ k,
   lam * ((1 + gamma + a) / (a + b)) ^ k, lam * ((1 + gamma + b) / (a + b)) ^ k)
/-- Unfolding lemma for `quadOperatorW`. -/
theorem quadOperatorW_def (k : ℕ) (lam gamma : ℝ) :
    quadOperatorW k lam gamma = fun (a, b, c, d) ↦
      (lam * ((1 + gamma + c) / (c + d)) ^ k, lam * ((1 + gamma + d) / (c + d)) ^ k,
       lam * ((1 + gamma + a) / (a + b)) ^ k, lam * ((1 + gamma + b) / (a + b)) ^ k) := by rfl
/-- Evaluation of `quadOperatorW` on a quadruple `(a, b, c, d)`. -/
@[simp, grind =] theorem quadOperatorW_apply (k : ℕ) (lam gamma a b c d : ℝ) :
    quadOperatorW k lam gamma (a, b, c, d) =
      (lam * ((1 + gamma + c) / (c + d)) ^ k, lam * ((1 + gamma + d) / (c + d)) ^ k,
       lam * ((1 + gamma + a) / (a + b)) ^ k, lam * ((1 + gamma + b) / (a + b)) ^ k) := by rfl

/-- Positive solutions of `q4System` coincide with positive fixed points of `quadOperatorW`. -/
theorem q4System_iff_fixedPt_quadOperatorW (k : ℕ) (lam gamma a b c d : ℝ) :
    q4System k lam gamma a b c d ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ quadOperatorW k lam gamma (a, b, c, d) = (a, b, c, d) := by
  simp only [q4System_iff, quadOperatorW_apply, Prod.mk.injEq]; tauto

/-- Diagonal invariant subspace $I_1 = \{(a, b, c, d) \in \mathbb{R}^4 \mid a = b = c = d\}$. -/
def invariantSetI1 : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 = x.2.1 ∧ x.2.1 = x.2.2.1 ∧ x.2.2.1 = x.2.2.2}
/-- Membership characterization for `invariantSetI1`. -/
@[simp, grind =] theorem mem_invariantSetI1_iff (a b c d : ℝ) :
    (a, b, c, d) ∈ invariantSetI1 ↔ a = b ∧ b = c ∧ c = d := by rfl
/-- Subspace $I_2 = \{(a, b, c, d) \in \mathbb{R}^4 \mid a = c \wedge b = d\}$. -/
def invariantSetI2 : Set (ℝ × ℝ × ℝ × ℝ) := {x | x.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2}
/-- Membership characterization for `invariantSetI2`. -/
@[simp, grind =] theorem mem_invariantSetI2_iff (a b c d : ℝ) :
    (a, b, c, d) ∈ invariantSetI2 ↔ a = c ∧ b = d := by rfl
/-- Subspace $I_3 = \{(a, b, c, d) \in \mathbb{R}^4 \mid a = d \wedge b = c\}$. -/
def invariantSetI3 : Set (ℝ × ℝ × ℝ × ℝ) := {x | x.1 = x.2.2.2 ∧ x.2.1 = x.2.2.1}
/-- Membership characterization for `invariantSetI3`. -/
@[simp, grind =] theorem mem_invariantSetI3_iff (a b c d : ℝ) :
    (a, b, c, d) ∈ invariantSetI3 ↔ a = d ∧ b = c := by rfl
/-- Subspace $I_4 = \{(a, b, c, d) \in \mathbb{R}^4 \mid a = b \wedge c = d\}$. -/
def invariantSetI4 : Set (ℝ × ℝ × ℝ × ℝ) := {x | x.1 = x.2.1 ∧ x.2.2.1 = x.2.2.2}
/-- Membership characterization for `invariantSetI4`. -/
@[simp, grind =] theorem mem_invariantSetI4_iff (a b c d : ℝ) :
    (a, b, c, d) ∈ invariantSetI4 ↔ a = b ∧ c = d := by rfl

/-- All four subspaces $I_1$, $I_2$, $I_3$, and $I_4$ are invariant under `quadOperatorW`. -/
theorem lemma6_invariant_sets (k : ℕ) (lam gamma : ℝ) :
    MapsTo (quadOperatorW k lam gamma) invariantSetI1 invariantSetI1 ∧
      MapsTo (quadOperatorW k lam gamma) invariantSetI2 invariantSetI2 ∧
      MapsTo (quadOperatorW k lam gamma) invariantSetI3 invariantSetI3 ∧
      MapsTo (quadOperatorW k lam gamma) invariantSetI4 invariantSetI4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c, d⟩ h; rw [mem_invariantSetI1_iff] at h; rcases h with ⟨rfl, rfl, rfl⟩; simp
  · rintro ⟨a, b, c, d⟩ h; rw [mem_invariantSetI2_iff] at h; rcases h with ⟨rfl, rfl⟩; simp
  · rintro ⟨a, b, c, d⟩ h
    rw [mem_invariantSetI3_iff] at h; rcases h with ⟨rfl, rfl⟩; simp [add_comm]
  · rintro ⟨a, b, c, d⟩ h; rw [mem_invariantSetI4_iff] at h; rcases h with ⟨rfl, rfl⟩; simp
private lemma tiBoundaryLaw_iff_diagonal_twoPeriodic {k : ℕ} {lam z : ℤ → ℝ} :
    (IsTIBoundaryLaw k lam z ∧ IsSpinPeriodic 4 z) ↔
      (IsTwoPeriodicTreeBoundaryLaw k lam z z ∧ IsPairSpinPeriodic 4 z z) := by
  rw [isTIBoundaryLaw_def, isTISolution_def, isSpinPeriodic_iff,
    isTwoPeriodicTreeBoundaryLaw_def, isTwoPeriodicTreeSolution_def, isPairSpinPeriodic_iff]
  exact ⟨fun ⟨⟨⟨hp, h⟩, hz0, hl0⟩, hq, hp4⟩ ↦
      ⟨⟨⟨hp, hp, fun i ↦ ⟨(h i).1, (h i).1, (h i).2, (h i).2⟩⟩, hz0, hz0, hl0⟩,
        hq, fun i ↦ ⟨hp4 i, hp4 i⟩⟩,
    fun ⟨⟨⟨hp, _, h⟩, hz0, _, hl0⟩, hq, hp4⟩ ↦
      ⟨⟨⟨hp, fun i ↦ ⟨(h i).1, (h i).2.2.1⟩⟩, hz0, hl0⟩, hq, fun i ↦ (hp4 i).1⟩⟩

/-- On $I_2$, $4$-periodic normalized $2$-periodic tree boundary laws coincide with $4$-periodic
normalized translation-invariant boundary laws (`z = zt`); on $I_1$, for $k \ge 2$, $\lambda > 0$,
and $\gamma > 0$, there is a unique such boundary law, which is non-normalisable. -/
theorem remark6_I1_I2_to_TI {k : ℕ} (hk : 2 ≤ k) {lam gamma : ℝ} (hlam : 0 < lam)
    (hgamma : 0 < gamma) :
    (∀ z zt : ℤ → ℝ,
      (IsTwoPeriodicTreeBoundaryLaw k (q4Activity lam gamma) z zt ∧ IsPairSpinPeriodic 4 z zt ∧
        (z 1, z 3, zt 1, zt 3) ∈ invariantSetI2) ↔
      (z = zt ∧ IsTIBoundaryLaw k (q4Activity lam gamma) z ∧ IsSpinPeriodic 4 z)) ∧
    ∃! z : ℤ → ℝ,
      IsTwoPeriodicTreeBoundaryLaw k (q4Activity lam gamma) z z ∧ IsPairSpinPeriodic 4 z z ∧
        (z 1, z 3, z 1, z 3) ∈ invariantSetI1 ∧ ¬ IsNormalisable z := by
  refine ⟨fun z zt ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hz, hper, hI2⟩
    obtain ⟨a, b, c, d, _, hz_eq, hzt_eq⟩ := (q4_boundaryLaw_iff_q4System hgamma z zt).1 ⟨hz, hper⟩
    rw [hz_eq, hzt_eq, (q4Seq_eval gamma a b).2.1, (q4Seq_eval gamma a b).2.2.2.1,
      (q4Seq_eval gamma c d).2.1, (q4Seq_eval gamma c d).2.2.2.1, mem_invariantSetI2_iff] at hI2
    have heq_z : z = zt := by rw [hz_eq, hzt_eq, hI2.1, hI2.2]
    rw [← heq_z] at hz hper; exact ⟨heq_z, tiBoundaryLaw_iff_diagonal_twoPeriodic.2 ⟨hz, hper⟩⟩
  · rintro ⟨rfl, hti, hper⟩
    obtain ⟨hbl, hp4⟩ := tiBoundaryLaw_iff_diagonal_twoPeriodic.1 ⟨hti, hper⟩
    exact ⟨hbl, hp4, ⟨rfl, rfl⟩⟩
  · obtain ⟨aStar, ⟨haStar_pos, haStar_fix⟩, haStar_uniq⟩ :=
      existsUnique_fixedPoint_paramMap (by omega : 1 ≤ k) hlam (c := 1 + gamma) (by linarith)
    let AStar := q4Seq gamma aStar aStar
    have heq_s : aStar = lam * ((1 + gamma + aStar) / (aStar + aStar)) ^ k := by
      rw [paramMap_apply] at haStar_fix
      rw [show aStar + aStar = 2 * aStar by ring]; exact haStar_fix.symm
    have hbl_star := (q4_boundaryLaw_iff_q4System hgamma AStar AStar).2
      ⟨aStar, aStar, aStar, aStar,
        ⟨haStar_pos, haStar_pos, haStar_pos, haStar_pos, heq_s, heq_s, heq_s, heq_s⟩, rfl, rfl⟩
    have hnn : ¬ IsNormalisable AStar := not_isNormalisable_of_isSpinPeriodic
      (isSpinPeriodic_four_q4Seq gamma aStar aStar) (q4Seq_eval gamma aStar aStar).1
    have hI1 : (AStar 1, AStar 3, AStar 1, AStar 3) ∈ invariantSetI1 := by
      dsimp only [AStar]
      rw [mem_invariantSetI1_iff, (q4Seq_eval gamma aStar aStar).2.1,
        (q4Seq_eval gamma aStar aStar).2.2.2.1]
      exact ⟨rfl, rfl, rfl⟩
    refine ⟨AStar, ⟨hbl_star.1, hbl_star.2, hI1, hnn⟩, fun z ⟨hz_bl, hz_per, hz_I1, _⟩ ↦ ?_⟩
    obtain ⟨a, b, c, d, hsys, hz_eq, hzt_eq⟩ :=
      (q4_boundaryLaw_iff_q4System hgamma z z).1 ⟨hz_bl, hz_per⟩
    rw [hz_eq, (q4Seq_eval gamma a b).2.1, (q4Seq_eval gamma a b).2.2.2.1,
      mem_invariantSetI1_iff] at hz_I1
    have hc_eq : c = a := by
      simpa [(q4Seq_eval gamma a b).2.1, (q4Seq_eval gamma c d).2.1] using
        (congrFun (hz_eq.symm.trans hzt_eq) 1).symm
    have hd_eq : d = b := by
      simpa [(q4Seq_eval gamma a b).2.2.2.1, (q4Seq_eval gamma c d).2.2.2.1] using
        (congrFun (hz_eq.symm.trans hzt_eq) 3).symm
    have ha_fix : paramMap k lam (1 + gamma) a = a := by
      rw [q4System_iff] at hsys
      calc paramMap k lam (1 + gamma) a
          = lam * ((1 + gamma + a) / (a + a)) ^ k := by
              rw [paramMap_apply, show a + a = 2 * a by ring]
        _ = lam * ((1 + gamma + c) / (c + d)) ^ k := by rw [hc_eq, hd_eq, ← hz_I1.1]
        _ = a := hsys.2.2.2.2.1.symm
    rw [hz_eq, ← hz_I1.1, haStar_uniq a ⟨hsys.1, ha_fix⟩]

/-! ### Case q = 4 on I₃ and I₄: Propositions 3 & 4 and Theorem 4 -/

/-- Reduced positive system on $I_3$. -/
def q4I3System (k : ℕ) (lam gamma a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧
    a = lam * ((1 + gamma + b) / (a + b)) ^ k ∧ b = lam * ((1 + gamma + a) / (a + b)) ^ k
/-- Characterization of `q4I3System`. -/
@[simp, grind =] theorem q4I3System_iff (k : ℕ) (lam g a b : ℝ) :
    q4I3System k lam g a b ↔ 0 < a ∧ 0 < b ∧
      a = lam * ((1 + g + b) / (a + b)) ^ k ∧ b = lam * ((1 + g + a) / (a + b)) ^ k := by rfl

/-- One-dimensional map $g(x) = \lambda ((1 + \gamma + x) / (2x))^k$ for $q = 4$ on $I_4$. -/
noncomputable def q4I4Map (k : ℕ) (lam gamma x : ℝ) : ℝ := lam * ((1 + gamma + x) / (2 * x)) ^ k
/-- Unfolding lemma for `q4I4Map`. -/
theorem q4I4Map_def (k : ℕ) (lam gamma : ℝ) :
    q4I4Map k lam gamma = fun x : ℝ ↦ lam * ((1 + gamma + x) / (2 * x)) ^ k := by rfl
/-- Evaluation of `q4I4Map`. -/
@[simp, grind =] theorem q4I4Map_apply (k : ℕ) (lam gamma x : ℝ) :
    q4I4Map k lam gamma x = lam * ((1 + gamma + x) / (2 * x)) ^ k := by rfl

/-- On $I_3$, for $k \ge 2$, $\lambda > 0$, and $\gamma > 0$, the $q = 4$ system has a unique
positive solution $(a^*, a^*, a^*, a^*)$ where $g(a^*) = a^*$. -/
theorem proposition3_I3_unique {k : ℕ} (hk : 2 ≤ k) {lam gamma : ℝ} (hlam : 0 < lam)
    (hgamma : 0 < gamma) :
    ∃! aStar : ℝ, 0 < aStar ∧ q4I4Map k lam gamma aStar = aStar ∧
      (∀ a b : ℝ, q4I3System k lam gamma a b ↔ a = aStar ∧ b = aStar) ∧
      (∀ a b c d : ℝ,
        (q4System k lam gamma a b c d ∧ (a, b, c, d) ∈ invariantSetI3) ↔
          a = aStar ∧ b = aStar ∧ c = aStar ∧ d = aStar) := by
  have hmap_eq : q4I4Map k lam gamma = paramMap k lam (1 + gamma) := by
    rw [q4I4Map_def, paramMap_def]
  obtain ⟨aStar, ⟨haStar_pos, haStar_fix⟩, haStar_uniq⟩ :=
    existsUnique_fixedPoint_paramMap (by omega : 1 ≤ k) hlam (c := 1 + gamma) (by linarith)
  have hI3_iff : ∀ a b : ℝ, q4I3System k lam gamma a b ↔ a = aStar ∧ b = aStar := fun a b ↦ by
    constructor
    · rintro ⟨ha, hb, heqa, heqb⟩
      have hab_pos : 0 < a + b := add_pos ha hb
      have hclear : ∀ {u v : ℝ}, u = lam * (v / (a + b)) ^ k → u * (a + b) ^ k = lam * v ^ k :=
        fun h ↦ by rw [h, div_pow, mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt (pow_pos hab_pos k))]
      have h1 := hclear heqa; have h2 := hclear heqb
      have hdiff_pow : (1 + gamma + b) ^ k - (1 + gamma + a) ^ k =
          (∑ j ∈ Finset.range k,
            (1 + gamma + b) ^ j * (1 + gamma + a) ^ (k - 1 - j)) * (b - a) := by
        linarith [geom_sum₂_mul (1 + gamma + b) (1 + gamma + a) k]
      have hfactor : (a - b) * ((a + b) ^ k + lam * ∑ j ∈ Finset.range k,
          (1 + gamma + b) ^ j * (1 + gamma + a) ^ (k - 1 - j)) = 0 := by
        have hlam_diff := congrArg (lam * ·) hdiff_pow
        calc (a - b) * ((a + b) ^ k + lam * ∑ j ∈ Finset.range k,
              (1 + gamma + b) ^ j * (1 + gamma + a) ^ (k - 1 - j))
            = a * (a + b) ^ k - b * (a + b) ^ k + lam * ((∑ j ∈ Finset.range k,
                (1 + gamma + b) ^ j * (1 + gamma + a) ^ (k - 1 - j)) * (a - b)) := by ring
          _ = 0 := by rw [h1, h2]; linarith
      have hbr_pos : 0 < (a + b) ^ k + lam * ∑ j ∈ Finset.range k,
          (1 + gamma + b) ^ j * (1 + gamma + a) ^ (k - 1 - j) :=
        add_pos_of_pos_of_nonneg (pow_pos hab_pos k)
          (mul_nonneg (le_of_lt hlam) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      have hab_eq : a = b :=
        sub_eq_zero.1 ((mul_eq_zero.1 hfactor).resolve_right (ne_of_gt hbr_pos))
      have ha_fix : paramMap k lam (1 + gamma) a = a := by
        rw [paramMap_apply, ← show a + b = 2 * a by linarith,
          ← show 1 + gamma + b = 1 + gamma + a by linarith, ← heqa]
      have ha_eq : a = aStar := haStar_uniq a ⟨ha, ha_fix⟩
      exact ⟨ha_eq, hab_eq.symm.trans ha_eq⟩
    · rintro ⟨ha_eq, hb_eq⟩; subst a; subst b
      have heq : lam * ((1 + gamma + aStar) / (aStar + aStar)) ^ k = aStar := by
        rw [paramMap_apply] at haStar_fix
        rw [show aStar + aStar = 2 * aStar by ring]; exact haStar_fix
      exact ⟨haStar_pos, haStar_pos, heq.symm, heq.symm⟩
  simp only [hmap_eq]
  refine ⟨aStar, ⟨haStar_pos, haStar_fix, hI3_iff, fun a b c d ↦ ?_⟩,
    fun y hy ↦ haStar_uniq y ⟨hy.1, hy.2.1⟩⟩
  rw [mem_invariantSetI3_iff]; constructor
  · rintro ⟨hsys, had, hbc⟩; subst d; subst c; rw [q4System_iff] at hsys
    obtain ⟨ha_eq, hb_eq⟩ := (hI3_iff a b).1
      ⟨hsys.1, hsys.2.1, by rw [add_comm a b]; exact hsys.2.2.2.2.1,
        by rw [add_comm a b]; exact hsys.2.2.2.2.2.1⟩
    exact ⟨ha_eq, hb_eq, hb_eq, ha_eq⟩
  · rintro ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩; subst a; subst b; subst c; subst d
    obtain ⟨ha_pos, _, heqa, _⟩ := (hI3_iff aStar aStar).2 ⟨rfl, rfl⟩
    exact ⟨⟨ha_pos, ha_pos, ha_pos, ha_pos, heqa, heqa, heqa, heqa⟩, ⟨rfl, rfl⟩⟩

/-- Smooth extension to $[0, \infty)$ of $h = g \circ g$ on $I_4$ with $h(0) = \lambda / 2^k$. -/
noncomputable def q4I4Composite (k : ℕ) (lam gamma x : ℝ) : ℝ :=
  lam * (1 / 2 + (1 + gamma) / (2 * lam) * (2 * x / (1 + gamma + x)) ^ k) ^ k
/-- Unfolding lemma for `q4I4Composite`. -/
theorem q4I4Composite_def (k : ℕ) (lam gamma : ℝ) :
    q4I4Composite k lam gamma = fun x : ℝ ↦
      lam * (1 / 2 + (1 + gamma) / (2 * lam) * (2 * x / (1 + gamma + x)) ^ k) ^ k := by rfl
/-- Evaluation of `q4I4Composite`. -/
@[simp, grind =] theorem q4I4Composite_apply (k : ℕ) (lam gamma x : ℝ) :
    q4I4Composite k lam gamma x =
      lam * (1 / 2 + (1 + gamma) / (2 * lam) * (2 * x / (1 + gamma + x)) ^ k) ^ k := by rfl
/-- For $x > 0$, $\lambda > 0$, $1 + \gamma > 0$, `q4I4Composite` agrees with $g \circ g$. -/
theorem q4I4Composite_eq_comp_of_pos {k : ℕ} {lam gamma x : ℝ} (hlam : 0 < lam)
    (hgamma : 0 < 1 + gamma) (hx : 0 < x) :
    q4I4Composite k lam gamma x = q4I4Map k lam gamma (q4I4Map k lam gamma x) := by
  have hc_eq : q4I4Composite k lam gamma x = paramComp k lam (1 + gamma) x := by
    rw [q4I4Composite_apply, paramComp_apply]
  rw [hc_eq, paramComp_eq_comp_of_pos hlam hgamma hx, paramMap_apply, paramMap_apply,
    q4I4Map_apply, q4I4Map_apply]

/-- Auxiliary function $r(x)$ governing the sign of $h''(x)$ on $I_4$. -/
noncomputable def q4I4AuxR (k : ℕ) (lam gamma x : ℝ) : ℝ :=
  q4I4Map k lam gamma x * (((k : ℝ) - 1) * (gamma + 1) - 2 * x) +
    (((k : ℝ) ^ 2 - 1) * (gamma + 1) - 2 * x) * (1 + gamma)
/-- Unfolding lemma for `q4I4AuxR`. -/
theorem q4I4AuxR_def (k : ℕ) (lam gamma : ℝ) :
    q4I4AuxR k lam gamma = fun x : ℝ ↦
      q4I4Map k lam gamma x * (((k : ℝ) - 1) * (gamma + 1) - 2 * x) +
        (((k : ℝ) ^ 2 - 1) * (gamma + 1) - 2 * x) * (1 + gamma) := by rfl
/-- Evaluation of `q4I4AuxR`. -/
@[simp, grind =] theorem q4I4AuxR_apply (k : ℕ) (lam gamma x : ℝ) :
    q4I4AuxR k lam gamma x =
      q4I4Map k lam gamma x * (((k : ℝ) - 1) * (gamma + 1) - 2 * x) +
        (((k : ℝ) ^ 2 - 1) * (gamma + 1) - 2 * x) * (1 + gamma) := by rfl

/-- Derivative formula, boundary signs, and strict decreasingness of $r$ on $(0, \infty)$. -/
theorem q4I4AuxR_properties {k : ℕ} (hk : 2 ≤ k) {lam gamma : ℝ} (hlam : 0 < lam)
    (hgamma : 0 < gamma) :
    (∀ x > 0, deriv (q4I4AuxR k lam gamma) x =
      -q4I4Map k lam gamma x / (x ^ 2 + (1 + gamma) * x) *
        (2 * x ^ 2 - 2 * ((k : ℝ) - 1) * (1 + gamma) * x +
          (k : ℝ) * (1 + gamma) ^ 2 * ((k : ℝ) - 1)) - 2 * (gamma + 1)) ∧
    StrictAntiOn (q4I4AuxR k lam gamma) (Ioi 0) ∧
    0 < q4I4AuxR k lam gamma (1 / 2) ∧
    q4I4AuxR k lam gamma ((((k : ℝ) ^ 2 - 1) * (gamma + 1)) / 2) < 0 := by
  have hk1 : 1 ≤ k := by omega
  have hk_ge : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have hc : 0 < 1 + gamma := by linarith
  have hrel : q4I4AuxR k lam gamma = paramAux k lam (1 + gamma) := by
    ext x; rw [q4I4AuxR_apply, paramAux_apply, q4I4Map_apply, paramMap_apply]; ring
  refine ⟨fun x hx ↦ ?_, hrel ▸ strictAntiOn_paramAux hk hlam hc, ?_, ?_⟩
  · rw [hrel, (hasDerivAt_paramAux hk1 hc hx).deriv, paramMap_apply, q4I4Map_apply]; ring
  · rw [q4I4AuxR_apply, q4I4Map_apply]
    have hg_pos : 0 < lam * ((1 + gamma + 1 / 2) / (2 * (1 / 2))) ^ k := by positivity
    have h1_pos : 0 < ((k : ℝ) - 1) * (gamma + 1) - 2 * (1 / 2) := by
      rw [show ((k : ℝ) - 1) * (gamma + 1) - 2 * (1 / 2) = ((k : ℝ) - 1) * gamma + ((k : ℝ) - 2)
        by ring]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hgamma) (by linarith)
    have h2_pos : 0 < (((k : ℝ) ^ 2 - 1) * (gamma + 1) - 2 * (1 / 2)) * (1 + gamma) := by
      rw [show ((k : ℝ) ^ 2 - 1) * (gamma + 1) - 2 * (1 / 2) =
        ((k : ℝ) ^ 2 - 1) * gamma + ((k : ℝ) ^ 2 - 2) by ring]
      exact mul_pos (add_pos (mul_pos (by nlinarith) hgamma) (by nlinarith)) hc
    nlinarith
  · let xhi : ℝ := (((k : ℝ) ^ 2 - 1) * (gamma + 1)) / 2
    have hg_pos : 0 < q4I4Map k lam gamma xhi := by
      rw [q4I4Map_apply, ← paramMap_apply]
      exact paramMap_pos k hlam hc (div_pos (mul_pos (by nlinarith) (by linarith)) (by norm_num))
    rw [show q4I4AuxR k lam gamma xhi =
      -q4I4Map k lam gamma xhi * ((k : ℝ) * ((k : ℝ) - 1) * (gamma + 1)) by
        rw [q4I4AuxR_apply]; dsimp [xhi]; ring]
    have hfac_pos : 0 < (k : ℝ) * ((k : ℝ) - 1) * (gamma + 1) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith

/-- For $k \ge 2$, $\lambda > 0$, $\gamma > 0$, `q4I4Composite k lam gamma` is $S$-shaped. -/
theorem isSShaped_q4I4Composite {k : ℕ} (hk : 2 ≤ k) {lam gamma : ℝ} (hlam : 0 < lam)
    (hgamma : 0 < gamma) : IsSShaped (q4I4Composite k lam gamma) := by
  have heq : q4I4Composite k lam gamma = paramComp k lam (1 + gamma) := by
    rw [q4I4Composite_def, paramComp_def]
  rw [heq]; exact isSShaped_paramComp hk hlam (by linarith)

/-- Reduced two-variable system $a = g(c)$, $c = g(a)$ on $I_4$. -/
def q4I4System (k : ℕ) (lam gamma a c : ℝ) : Prop :=
  0 < a ∧ 0 < c ∧ a = q4I4Map k lam gamma c ∧ c = q4I4Map k lam gamma a
/-- Characterization of `q4I4System`. -/
@[simp, grind =] theorem q4I4System_iff (k : ℕ) (lam gamma a c : ℝ) :
    q4I4System k lam gamma a c ↔
      0 < a ∧ 0 < c ∧ a = q4I4Map k lam gamma c ∧ c = q4I4Map k lam gamma a := by rfl

/-- Solution classification for the $q = 4$ system on $I_4$ with threshold
$\lambda_{cr}^{(3)}(k, \gamma)$. -/
theorem proposition4_I4_solutions {k : ℕ} (hk : 2 ≤ k) {lam gamma : ℝ} (hlam : 0 < lam)
    (hgamma : 0 < gamma) :
    ∃! aStar : ℝ, 0 < aStar ∧ q4I4Map k lam gamma aStar = aStar ∧
      ((lambdaCr3 k gamma ≤ lam → ∀ a c : ℝ, q4I4System k lam gamma a c ↔ a = aStar ∧ c = aStar) ∧
        (lam < lambdaCr3 k gamma → ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < aStar ∧ aStar < a₂ ∧
          q4I4System k lam gamma a₁ a₂ ∧ ∀ a c : ℝ, q4I4System k lam gamma a c ↔
            (a = aStar ∧ c = aStar) ∨ (a = a₁ ∧ c = a₂) ∨ (a = a₂ ∧ c = a₁))) := by
  have hcrit_eq : paramCrit k (1 + gamma) = lambdaCr3 k gamma := by
    rw [lambdaCr3_def, paramCrit_apply]; ring
  have hmap_eq : q4I4Map k lam gamma = paramMap k lam (1 + gamma) := by
    rw [q4I4Map_def, paramMap_def]
  obtain ⟨aStar, ⟨haStar_pos, haStar_fix, haStar_uniq⟩, hge, hlt⟩ :=
    paramSystem_classification hk hlam (c := 1 + gamma) (by linarith)
  rw [hcrit_eq] at hge hlt
  simp only [q4I4System_iff, hmap_eq]
  refine ⟨aStar, ⟨haStar_pos, haStar_fix, hge, fun hlt_lam ↦ ?_⟩,
    fun y hy ↦ haStar_uniq y hy.1 hy.2.1⟩
  obtain ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, h12, h21, hiff⟩ := hlt hlt_lam
  exact ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, ⟨ha₁_pos, lt_trans haStar_pos ha₂_gt, h12, h21⟩, hiff⟩
private lemma q4_I4_boundaryLaw_iff {k : ℕ} {lam gamma : ℝ} (hgamma : 0 < gamma) (z zt : ℤ → ℝ) :
    (IsTwoPeriodicTreeBoundaryLaw k (q4Activity lam gamma) z zt ∧
      IsPairSpinPeriodic 4 z zt ∧ (z 1, z 3, zt 1, zt 3) ∈ invariantSetI4) ↔
      ∃ a c : ℝ, q4I4System k lam gamma a c ∧ z = q4Seq gamma a a ∧ zt = q4Seq gamma c c := by
  constructor
  · rintro ⟨hz, hper, hI4⟩
    obtain ⟨a, b, c, d, hsys, hz_eq, hzt_eq⟩ :=
      (q4_boundaryLaw_iff_q4System hgamma z zt).1 ⟨hz, hper⟩
    rw [hz_eq, hzt_eq, (q4Seq_eval gamma a b).2.1, (q4Seq_eval gamma a b).2.2.2.1,
      (q4Seq_eval gamma c d).2.1, (q4Seq_eval gamma c d).2.2.2.1, mem_invariantSetI4_iff] at hI4
    rw [q4System_iff] at hsys; rw [← hI4.1] at hz_eq hsys; rw [← hI4.2] at hzt_eq hsys
    exact ⟨a, c, ⟨hsys.1, hsys.2.2.1,
      by rw [q4I4Map_apply, ← show c + c = 2 * c by ring]; exact hsys.2.2.2.2.1,
      by rw [q4I4Map_apply, ← show a + a = 2 * a by ring]; exact hsys.2.2.2.2.2.2.1⟩,
      hz_eq, hzt_eq⟩
  · rintro ⟨a, c, ⟨ha_pos, hc_pos, hac, hca⟩, rfl, rfl⟩
    have heqa : a = lam * ((1 + gamma + c) / (c + c)) ^ k := by
      rw [show c + c = 2 * c by ring, ← q4I4Map_apply, hac]
    have heqc : c = lam * ((1 + gamma + a) / (a + a)) ^ k := by
      rw [show a + a = 2 * a by ring, ← q4I4Map_apply, hca]
    obtain ⟨hz, hper⟩ := (q4_boundaryLaw_iff_q4System hgamma (q4Seq gamma a a) (q4Seq gamma c c)).2
      ⟨a, a, c, c, ⟨ha_pos, ha_pos, hc_pos, hc_pos, heqa, heqa, heqc, heqc⟩, rfl, rfl⟩
    refine ⟨hz, hper, ?_⟩
    rw [mem_invariantSetI4_iff, (q4Seq_eval gamma a a).2.1, (q4Seq_eval gamma a a).2.2.2.1,
      (q4Seq_eval gamma c c).2.1, (q4Seq_eval gamma c c).2.2.2.1]
    exact ⟨rfl, rfl⟩

/-- Classification of $4$-periodic normalized $2$-periodic tree boundary laws on $I_3$ (unique
translation-invariant $(A^*, A^*)$) and on $I_4$ (phase transition at
$\lambda_{cr}^{(3)}(k, \gamma)$ between unique $(A^*, A^*)$ and three non-normalisable laws). -/
theorem theorem4_q4_periodic_classification {k : ℕ} (hk : 2 ≤ k) {lam gamma : ℝ}
    (hlam : 0 < lam) (hgamma : 0 < gamma) :
    ∃! aStar : ℝ, 0 < aStar ∧ q4I4Map k lam gamma aStar = aStar ∧
      let AStar := q4Seq gamma aStar aStar
      IsTIBoundaryLaw k (q4Activity lam gamma) AStar ∧
      IsSpinPeriodic 4 AStar ∧ ¬ IsNormalisable AStar ∧
      (∀ z zt : ℤ → ℝ,
        (IsTwoPeriodicTreeBoundaryLaw k (q4Activity lam gamma) z zt ∧ IsPairSpinPeriodic 4 z zt ∧
          (z 1, z 3, zt 1, zt 3) ∈ invariantSetI3) ↔ z = AStar ∧ zt = AStar) ∧
      ((lambdaCr3 k gamma ≤ lam → ∀ z zt : ℤ → ℝ,
          (IsTwoPeriodicTreeBoundaryLaw k (q4Activity lam gamma) z zt ∧
            IsPairSpinPeriodic 4 z zt ∧ (z 1, z 3, zt 1, zt 3) ∈ invariantSetI4) ↔
            z = AStar ∧ zt = AStar) ∧
        (lam < lambdaCr3 k gamma → ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < aStar ∧ aStar < a₂ ∧
          q4I4System k lam gamma a₁ a₂ ∧
          let A₁ := q4Seq gamma a₁ a₁; let A₂ := q4Seq gamma a₂ a₂
          A₁ ≠ A₂ ∧ ¬ IsNormalisable A₁ ∧ ¬ IsNormalisable A₂ ∧ ∀ z zt : ℤ → ℝ,
            (IsTwoPeriodicTreeBoundaryLaw k (q4Activity lam gamma) z zt ∧
              IsPairSpinPeriodic 4 z zt ∧ (z 1, z 3, zt 1, zt 3) ∈ invariantSetI4) ↔
              (z = AStar ∧ zt = AStar) ∨ (z = A₁ ∧ zt = A₂) ∨ (z = A₂ ∧ zt = A₁))) := by
  have hmap_eq : paramMap k lam (1 + gamma) = q4I4Map k lam gamma := by
    ext x; rw [paramMap_apply, q4I4Map_apply]
  obtain ⟨afp, ⟨haStar_pos, haStar_fix_p⟩, hfp_uniq_p⟩ :=
    existsUnique_fixedPoint_paramMap (by omega : 1 ≤ k) hlam (c := 1 + gamma) (by linarith)
  have haStar_fix : q4I4Map k lam gamma afp = afp := by rwa [← hmap_eq]
  have hfp_uniq : ∀ y : ℝ, 0 < y ∧ q4I4Map k lam gamma y = y → y = afp := fun y ⟨hy1, hy2⟩ ↦
    hfp_uniq_p y ⟨hy1, by rwa [hmap_eq]⟩
  obtain ⟨a3, ⟨ha3_pos, ha3_fix, _, hI3_char⟩, _⟩ := proposition3_I3_unique hk hlam hgamma
  obtain ⟨a4, ⟨ha4_pos, ha4_fix, hI4_ge, hI4_lt⟩, _⟩ := proposition4_I4_solutions hk hlam hgamma
  have ha3_eq : a3 = afp := hfp_uniq a3 ⟨ha3_pos, ha3_fix⟩
  have ha4_eq : a4 = afp := hfp_uniq a4 ⟨ha4_pos, ha4_fix⟩
  subst a3; subst a4
  let AStar := q4Seq gamma afp afp
  have hsys_star : q4I4System k lam gamma afp afp :=
    ⟨haStar_pos, haStar_pos, haStar_fix.symm, haStar_fix.symm⟩
  obtain ⟨hbl_star, hper_star, _⟩ := (q4_I4_boundaryLaw_iff hgamma AStar AStar).2
    ⟨afp, afp, hsys_star, rfl, rfl⟩
  obtain ⟨hti_star, hsp4_star⟩ := tiBoundaryLaw_iff_diagonal_twoPeriodic.2 ⟨hbl_star, hper_star⟩
  refine ⟨afp, ⟨haStar_pos, haStar_fix, hti_star, hsp4_star,
    not_isNormalisable_of_isSpinPeriodic hsp4_star (q4Seq_eval gamma afp afp).1,
    fun z zt ↦ ?_, fun hlam_ge z zt ↦ ?_, fun hlam_lt ↦ ?_⟩,
    fun y hy ↦ hfp_uniq y ⟨hy.1, hy.2.1⟩⟩
  · constructor
    · rintro ⟨hz, hper, hI3⟩
      obtain ⟨a, b, c, d, hsys, hz_eq, hzt_eq⟩ :=
        (q4_boundaryLaw_iff_q4System hgamma z zt).1 ⟨hz, hper⟩
      rw [hz_eq, hzt_eq, (q4Seq_eval gamma a b).2.1, (q4Seq_eval gamma a b).2.2.2.1,
        (q4Seq_eval gamma c d).2.1, (q4Seq_eval gamma c d).2.2.2.1] at hI3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := (hI3_char a b c d).1 ⟨hsys, hI3⟩
      exact ⟨hz_eq, hzt_eq⟩
    · rintro ⟨rfl, rfl⟩; refine ⟨hbl_star, hper_star, ?_⟩
      rw [mem_invariantSetI3_iff, (q4Seq_eval gamma afp afp).2.1,
        (q4Seq_eval gamma afp afp).2.2.2.1]
      exact ⟨rfl, rfl⟩
  · rw [q4_I4_boundaryLaw_iff hgamma]
    refine ⟨fun ⟨a, c, hs, h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨afp, afp, hsys_star, h1, h2⟩⟩
    obtain ⟨rfl, rfl⟩ := (hI4_ge hlam_ge a c).1 hs; exact ⟨h1, h2⟩
  · obtain ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, hsys12, hiff⟩ := hI4_lt hlam_lt
    have hne_seq : q4Seq gamma a₁ a₁ ≠ q4Seq gamma a₂ a₂ := fun h ↦ by
      have h1 := congrFun h 1
      rw [(q4Seq_eval gamma a₁ a₁).2.1, (q4Seq_eval gamma a₂ a₂).2.1] at h1
      exact ne_of_lt (lt_trans ha₁_lt ha₂_gt) h1
    refine ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, hsys12, hne_seq,
      not_isNormalisable_of_isSpinPeriodic (isSpinPeriodic_four_q4Seq gamma a₁ a₁)
        (q4Seq_eval gamma a₁ a₁).1,
      not_isNormalisable_of_isSpinPeriodic (isSpinPeriodic_four_q4Seq gamma a₂ a₂)
        (q4Seq_eval gamma a₂ a₂).1, fun z zt ↦ ?_⟩
    rw [q4_I4_boundaryLaw_iff hgamma]
    refine ⟨fun ⟨a, c, hs, h1, h2⟩ ↦ ?_, ?_⟩
    · rcases (hiff a c).1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h1, h2]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨afp, afp, hsys_star, rfl, rfl⟩, ⟨a₁, a₂, hsys12, rfl, rfl⟩,
        ⟨a₂, a₁, ⟨hsys12.2.1, hsys12.1, hsys12.2.2.2, hsys12.2.2.1⟩, rfl, rfl⟩]

/-- Root single-site cylinder evaluation at spin `1` for a normalized Gibbs measure of a
$2$-periodic tree boundary law `(z, zt)`. -/
theorem IsGibbsMeasureOfBoundaryLaw.cylinder_singleton_one_of_twoPeriodicTree {V : Type*}
    {T : SimpleGraph V} [T.LocallyFinite] {k : ℕ} (hT : IsCayleyTree T k) {x₀ : V}
    {lam z zt : ℤ → ℝ} (hlam : ∀ i, 0 < lam i) (htp : IsTwoPeriodicTreeBoundaryLaw k lam z zt)
    {μ : MeasureTheory.Measure (V → ℤ)}
    (hμ : IsGibbsMeasureOfBoundaryLaw T x₀ lam (fun x ↦ if Even (T.dist x₀ x) then z else zt) μ)
    (hnorm : μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1) :
    μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) =
      ENNReal.ofReal (lam 1 * ((zt 0 + zt 1 + zt 2) / (zt (-1) + zt 1)) ^ (k + 1)) := by
  obtain ⟨hTree, hreg⟩ := (isCayleyTree_def T k).mp hT
  obtain ⟨hsol, _, _, hlam0⟩ := (isTwoPeriodicTreeBoundaryLaw_def k lam z zt).mp htp
  have hzt_pos := ((isTwoPeriodicTreeSolution_def k lam z zt).mp hsol).2.1
  have hcard : (T.neighborFinset x₀).card = k + 1 := hreg x₀
  rw [hμ.cylinder_singleton_eq_of_norm hT hlam hlam0 hnorm, finiteVolumeWeight_singleton_apply]
  have hden_pos : 0 < zt (-1) + zt 1 := by linarith [hzt_pos (-1), hzt_pos 1]
  have hnum_pos : 0 < zt 0 + zt 1 + zt 2 := by linarith [hzt_pos 0, hzt_pos 1, hzt_pos 2]
  have hprod : (∏ y ∈ T.neighborFinset x₀,
      ENNReal.ofReal (wandBranchSum (fun x ↦ if Even (T.dist x₀ x) then z else zt) y 1 /
        ((if Even (T.dist x₀ y) then z else zt) (-1) +
          (if Even (T.dist x₀ y) then z else zt) 1))) =
      ENNReal.ofReal (((zt 0 + zt 1 + zt 2) / (zt (-1) + zt 1)) ^ (k + 1)) := by
    have hcongr : ∀ y ∈ T.neighborFinset x₀,
        ENNReal.ofReal (wandBranchSum (fun x ↦ if Even (T.dist x₀ x) then z else zt) y 1 /
          ((if Even (T.dist x₀ y) then z else zt) (-1) +
            (if Even (T.dist x₀ y) then z else zt) 1)) =
        ENNReal.ofReal ((zt 0 + zt 1 + zt 2) / (zt (-1) + zt 1)) := by
      intro y hy
      have hy_odd : ¬ Even (T.dist x₀ y) :=
        (tree_adj_dist_parity hTree x₀ ((T.mem_neighborFinset x₀ y).mp hy)).2.mp (by simp)
      rw [show (1 : ℤ) = 2 * 0 + 1 by ring, wandBranchSum_two_mul_add_one]
      simp [hy_odd]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard,
      ENNReal.ofReal_pow (le_of_lt (div_pos hnum_pos hden_pos))]
  rw [hprod, ← ENNReal.ofReal_mul (le_of_lt (hlam 1))]

/-- On any Cayley tree `(T, x₀)` of order `k ≥ 2` and `lam > 0`, the unique fixed point `aStar`
of `q2Map k lam` yields a unique normalized $2$-periodic non-probability Gibbs measure `μ₀` for
`(A*, A*)`, which is also translation-invariant (`IsQPeriodicTIGibbsMeasure`). For
`lambdaCr2 k ≤ lam`, every $2$-periodic tree Gibbs measure has boundary law `(A*, A*)`; for
`0 < lam < lambdaCr2 k`, there exist three pairwise distinct normalized $2$-periodic
non-probability Gibbs measures `μ₀, μ₁, μ₂` corresponding to `(A*, A*), (A₁, A₂), (A₂, A₁)`,
exhausting all such measures up to normalization. -/
theorem theorem3_q2_gibbs_measures {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {k : ℕ} (hk : 2 ≤ k) (hT : IsCayleyTree T k) (x₀ : V) {lam : ℝ} (hlam : 0 < lam) :
    ∃ aStar : ℝ, 0 < aStar ∧ q2Map k lam aStar = aStar ∧
      let AStar := q2Seq aStar
      (∃! μ₀ : MeasureTheory.Measure (V → ℤ),
        IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q2Activity lam) 2 AStar AStar μ₀ ∧
          IsQPeriodicTIGibbsMeasure T x₀ (q2Activity lam) 2 AStar μ₀ ∧
          μ₀ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ₀ Set.univ = ⊤) ∧
      ((lambdaCr2 k ≤ lam → ∀ {z zt : ℤ → ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
          IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q2Activity lam) 2 z zt μ →
            z = AStar ∧ zt = AStar ∧
              IsQPeriodicTIGibbsMeasure T x₀ (q2Activity lam) 2 AStar μ ∧ μ Set.univ = ⊤) ∧
        (lam < lambdaCr2 k → ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < aStar ∧ aStar < a₂ ∧
          let A₁ := q2Seq a₁; let A₂ := q2Seq a₂
          A₁ ≠ A₂ ∧
          (∃ μ₀ μ₁ μ₂ : MeasureTheory.Measure (V → ℤ),
            μ₀ ≠ μ₁ ∧ μ₀ ≠ μ₂ ∧ μ₁ ≠ μ₂ ∧
            IsQPeriodicTIGibbsMeasure T x₀ (q2Activity lam) 2 AStar μ₀ ∧
            (∀ μ, (IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q2Activity lam) 2 AStar AStar μ ∧
              μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤) ↔ μ = μ₀) ∧
            (∀ μ, (IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q2Activity lam) 2 A₁ A₂ μ ∧
              μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤) ↔ μ = μ₁) ∧
            (∀ μ, (IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q2Activity lam) 2 A₂ A₁ μ ∧
              μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤) ↔ μ = μ₂)) ∧
          ∀ {z zt : ℤ → ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
            IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q2Activity lam) 2 z zt μ →
              ((z = AStar ∧ zt = AStar) ∨ (z = A₁ ∧ zt = A₂) ∨ (z = A₂ ∧ zt = A₁)) ∧
                μ Set.univ = ⊤)) := by
  obtain ⟨aStar, ⟨haStar_pos, haStar_fix, hti_star, hsp2_star, _, hge, hlt⟩, _⟩ :=
    theorem3_q2_periodic_classification hk hlam
  have hlam_pos : ∀ i : ℤ, 0 < q2Activity lam i := fun i ↦ by
    rw [q2Activity_apply]; split_ifs; exacts [zero_lt_one, hlam]
  have hdeg : T.degree x₀ - 1 = k := by have := ((isCayleyTree_def T k).1 hT).2 x₀; omega
  have hex_pair : ∀ {z zt : ℤ → ℝ},
      IsTwoPeriodicTreeBoundaryLaw k (q2Activity lam) z zt → IsPairSpinPeriodic 2 z zt →
      ∃! μ : MeasureTheory.Measure (V → ℤ),
        IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q2Activity lam) 2 z zt μ ∧
          μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤ := by
    intro z zt hz hper
    obtain ⟨μ, ⟨hμ_g, hμ_n, hμ_t⟩, hμ_u⟩ := hz.exists_isGibbsMeasure hT x₀ hlam_pos
    refine ⟨μ, ⟨by rw [isQPeriodicTwoPeriodicGibbsMeasure_def, hdeg]; exact ⟨hz, hper, hμ_g⟩,
      hμ_n, hμ_t 2 hper⟩, fun μ' ⟨hμ'_qp, hμ'_n, _⟩ ↦ ?_⟩
    have hμ'_g := ((isQPeriodicTwoPeriodicGibbsMeasure_def T x₀ _ 2 z zt μ').1 hμ'_qp).2.2
    exact hμ_u μ' ⟨hμ'_g, hμ'_n, fun q hq ↦
      hμ'_g.measure_univ_eq_top_of_twoPeriodicTree_periodic hT hlam_pos hz hq⟩
  have hti_of_tp : ∀ {μ : MeasureTheory.Measure (V → ℤ)},
      IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q2Activity lam) 2 (q2Seq aStar) (q2Seq aStar) μ →
      IsQPeriodicTIGibbsMeasure T x₀ (q2Activity lam) 2 (q2Seq aStar) μ := fun hμ ↦ by
    rw [isQPeriodicTwoPeriodicGibbsMeasure_def] at hμ
    simp only [ite_self] at hμ
    rw [isQPeriodicTIGibbsMeasure_def, hdeg]
    exact ⟨hti_star, hsp2_star, hμ.2.2⟩
  have hsys_star : q2System k lam aStar aStar :=
    ⟨haStar_pos, haStar_pos, haStar_fix.symm, haStar_fix.symm⟩
  obtain ⟨hz_star, hper_star⟩ :=
    (q2_boundaryLaw_iff_q2System hlam (q2Seq aStar) (q2Seq aStar)).2
      ⟨aStar, aStar, hsys_star, rfl, rfl⟩
  obtain ⟨μ₀, ⟨hμ₀_tp, hμ₀_n, hμ₀_t⟩, hμ₀_u⟩ := hex_pair hz_star hper_star
  refine ⟨aStar, haStar_pos, haStar_fix,
    ⟨μ₀, ⟨hμ₀_tp, hti_of_tp hμ₀_tp, hμ₀_n, hμ₀_t⟩,
      fun μ' ⟨h1, _, h3, h4⟩ ↦ hμ₀_u μ' ⟨h1, h3, h4⟩⟩, ?_, ?_⟩
  · intro hlam_ge z zt μ hμ
    have hμ' := hμ
    rw [isQPeriodicTwoPeriodicGibbsMeasure_def, hdeg] at hμ
    obtain ⟨h1, h2⟩ := (hge hlam_ge z zt).1 ⟨hμ.1, hμ.2.1⟩
    subst h1; subst h2
    exact ⟨rfl, rfl, hti_of_tp hμ',
      hμ.2.2.measure_univ_eq_top_of_twoPeriodicTree_periodic hT hlam_pos hμ.1 hμ.2.1⟩
  · intro hlam_lt
    obtain ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, _, hne12, _, _, hiff⟩ := hlt hlam_lt
    obtain ⟨hz12, hper12⟩ := (hiff (q2Seq a₁) (q2Seq a₂)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨hz21, hper21⟩ := (hiff (q2Seq a₂) (q2Seq a₁)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    obtain ⟨μ₁, hμ₁, hμ₁_u⟩ := hex_pair hz12 hper12
    obtain ⟨μ₂, hμ₂, hμ₂_u⟩ := hex_pair hz21 hper21
    have hcyl1 : ∀ {a b : ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
        IsTwoPeriodicTreeBoundaryLaw k (q2Activity lam) (q2Seq a) (q2Seq b) →
        IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q2Activity lam) 2 (q2Seq a) (q2Seq b) μ →
        μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 →
        μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) =
          ENNReal.ofReal (lam * ((2 + b) / (2 * b)) ^ (k + 1)) := by
      intro a b μ htp hqp hnorm
      have hg := ((isQPeriodicTwoPeriodicGibbsMeasure_def T x₀ _ 2 _ _ μ).1 hqp).2.2
      have h := hg.cylinder_singleton_one_of_twoPeriodicTree hT hlam_pos htp hnorm
      simp only [q2Activity_apply, q2Seq_apply, Even.zero, show Even (2 : ℤ) by decide,
        show ¬ Even (1 : ℤ) by decide, show ¬ Even (-1 : ℤ) by decide, ↓reduceIte] at h
      rw [h]; congr 2; congr 1; ring
    have hc0 := hcyl1 hz_star hμ₀_tp hμ₀_n
    have hc1 := hcyl1 hz12 hμ₁.1 hμ₁.2.1
    have hc2 := hcyl1 hz21 hμ₂.1 hμ₂.2.1
    have hanti_val : ∀ {u v : ℝ}, 0 < u → u < v →
        ENNReal.ofReal (lam * ((2 + v) / (2 * v)) ^ (k + 1)) <
          ENNReal.ofReal (lam * ((2 + u) / (2 * u)) ^ (k + 1)) := by
      intro u v hu huv
      have hv : 0 < v := lt_trans hu huv
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (mul_lt_mul_of_pos_left ?_ hlam)
      refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h1_lt_0 : μ₁ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) <
        μ₀ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) := by
      rw [hc1, hc0]; exact hanti_val haStar_pos ha₂_gt
    have h0_lt_2 : μ₀ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) <
        μ₂ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) := by
      rw [hc0, hc2]; exact hanti_val ha₁_pos ha₁_lt
    refine ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, hne12,
      ⟨μ₀, μ₁, μ₂,
        fun h ↦ (ne_of_lt h1_lt_0) (congrArg (· (MeasureTheory.cylinder {x₀} {fun _ ↦ 1})) h).symm,
        fun h ↦ (ne_of_lt h0_lt_2) (congrArg (· (MeasureTheory.cylinder {x₀} {fun _ ↦ 1})) h),
        fun h ↦ (ne_of_lt (lt_trans h1_lt_0 h0_lt_2))
          (congrArg (· (MeasureTheory.cylinder {x₀} {fun _ ↦ 1})) h),
        hti_of_tp hμ₀_tp,
        fun μ ↦ ⟨fun h ↦ hμ₀_u μ h, fun h ↦ h ▸ ⟨hμ₀_tp, hμ₀_n, hμ₀_t⟩⟩,
        fun μ ↦ ⟨fun h ↦ hμ₁_u μ h, fun h ↦ h ▸ hμ₁⟩,
        fun μ ↦ ⟨fun h ↦ hμ₂_u μ h, fun h ↦ h ▸ hμ₂⟩⟩,
      fun {z zt μ} hμ ↦ ?_⟩
    rw [isQPeriodicTwoPeriodicGibbsMeasure_def, hdeg] at hμ
    exact ⟨(hiff z zt).1 ⟨hμ.1, hμ.2.1⟩,
      hμ.2.2.measure_univ_eq_top_of_twoPeriodicTree_periodic hT hlam_pos hμ.1 hμ.2.1⟩

/-- On any Cayley tree `(T, x₀)` of order `k ≥ 2`, `lam > 0`, and `gamma > 0`:
1. On `invariantSetI3`, there is a unique normalized $4$-periodic non-probability Gibbs measure
   `μ₀`, which is translation-invariant (`IsQPeriodicTIGibbsMeasure`) and coincides with the unique
   normalized $4$-periodic translation-invariant non-probability Gibbs measure on `invariantSetI1`.
2. On `invariantSetI4`, for `lambdaCr3 k gamma ≤ lam` there is a unique normalized $4$-periodic
   non-probability Gibbs measure (namely `μ₀`, which is translation-invariant), whereas for
   `0 < lam < lambdaCr3 k gamma` there are three pairwise distinct normalized $4$-periodic
   non-probability Gibbs measures `μ₀, μ₁, μ₂` corresponding to `(A*, A*), (A₁, A₂), (A₂, A₁)`,
   exhausting all $4$-periodic Gibbs measures on `invariantSetI4` up to normalization. -/
theorem theorem4_q4_gibbs_measures {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {k : ℕ} (hk : 2 ≤ k) (hT : IsCayleyTree T k) (x₀ : V) {lam gamma : ℝ}
    (hlam : 0 < lam) (hgamma : 0 < gamma) :
    ∃ aStar : ℝ, 0 < aStar ∧ q4I4Map k lam gamma aStar = aStar ∧
      let AStar := q4Seq gamma aStar aStar
      (AStar 1, AStar 3, AStar 1, AStar 3) ∈ invariantSetI1 ∧
      (∃! μ₀ : MeasureTheory.Measure (V → ℤ),
        IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4 AStar AStar μ₀ ∧
          IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam gamma) 4 AStar μ₀ ∧
          μ₀ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ₀ Set.univ = ⊤) ∧
      (∀ {z : ℤ → ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
        IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam gamma) 4 z μ →
          (z 1, z 3, z 1, z 3) ∈ invariantSetI1 →
            z = AStar ∧
              IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4 AStar AStar μ ∧
              μ Set.univ = ⊤) ∧
      (∀ {z zt : ℤ → ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
        IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4 z zt μ →
          (z 1, z 3, zt 1, zt 3) ∈ invariantSetI3 →
            z = AStar ∧ zt = AStar ∧
              IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam gamma) 4 AStar μ ∧ μ Set.univ = ⊤) ∧
      ((lambdaCr3 k gamma ≤ lam → ∀ {z zt : ℤ → ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
          IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4 z zt μ →
            (z 1, z 3, zt 1, zt 3) ∈ invariantSetI4 →
              z = AStar ∧ zt = AStar ∧
                IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam gamma) 4 AStar μ ∧ μ Set.univ = ⊤) ∧
        (lam < lambdaCr3 k gamma → ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ < aStar ∧ aStar < a₂ ∧
          let A₁ := q4Seq gamma a₁ a₁; let A₂ := q4Seq gamma a₂ a₂
          A₁ ≠ A₂ ∧
          (∃ μ₀ μ₁ μ₂ : MeasureTheory.Measure (V → ℤ),
            μ₀ ≠ μ₁ ∧ μ₀ ≠ μ₂ ∧ μ₁ ≠ μ₂ ∧
            IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam gamma) 4 AStar μ₀ ∧
            (∀ μ, (IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4 AStar AStar μ ∧
              μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤) ↔ μ = μ₀) ∧
            (∀ μ, (IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4 A₁ A₂ μ ∧
              μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤) ↔ μ = μ₁) ∧
            (∀ μ, (IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4 A₂ A₁ μ ∧
              μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤) ↔ μ = μ₂)) ∧
          ∀ {z zt : ℤ → ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
            IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4 z zt μ →
              (z 1, z 3, zt 1, zt 3) ∈ invariantSetI4 →
                ((z = AStar ∧ zt = AStar) ∨ (z = A₁ ∧ zt = A₂) ∨ (z = A₂ ∧ zt = A₁)) ∧
                  μ Set.univ = ⊤)) := by
  obtain ⟨aStar, ⟨haStar_pos, haStar_fix, hti_star, hsp4_star, _, hI3, hI4_ge, hI4_lt⟩, _⟩ :=
    theorem4_q4_periodic_classification hk hlam hgamma
  have hlam_pos : ∀ i : ℤ, 0 < q4Activity lam gamma i := fun i ↦ by
    rw [q4Activity_apply]; split_ifs; exacts [zero_lt_one, hgamma, hlam]
  have hdeg : T.degree x₀ - 1 = k := by have := ((isCayleyTree_def T k).1 hT).2 x₀; omega
  have hex_pair : ∀ {z zt : ℤ → ℝ},
      IsTwoPeriodicTreeBoundaryLaw k (q4Activity lam gamma) z zt → IsPairSpinPeriodic 4 z zt →
      ∃! μ : MeasureTheory.Measure (V → ℤ),
        IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4 z zt μ ∧
          μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 ∧ μ Set.univ = ⊤ := by
    intro z zt hz hper
    obtain ⟨μ, ⟨hμ_g, hμ_n, hμ_t⟩, hμ_u⟩ := hz.exists_isGibbsMeasure hT x₀ hlam_pos
    refine ⟨μ, ⟨by rw [isQPeriodicTwoPeriodicGibbsMeasure_def, hdeg]; exact ⟨hz, hper, hμ_g⟩,
      hμ_n, hμ_t 4 hper⟩, fun μ' ⟨hμ'_qp, hμ'_n, _⟩ ↦ ?_⟩
    have hμ'_g := ((isQPeriodicTwoPeriodicGibbsMeasure_def T x₀ _ 4 z zt μ').1 hμ'_qp).2.2
    exact hμ_u μ' ⟨hμ'_g, hμ'_n, fun q hq ↦
      hμ'_g.measure_univ_eq_top_of_twoPeriodicTree_periodic hT hlam_pos hz hq⟩
  obtain ⟨hz_star, hper_star, _⟩ := (hI3 (q4Seq gamma aStar aStar) (q4Seq gamma aStar aStar)).2
    ⟨rfl, rfl⟩
  have hI1_star : ((q4Seq gamma aStar aStar) 1, (q4Seq gamma aStar aStar) 3,
      (q4Seq gamma aStar aStar) 1, (q4Seq gamma aStar aStar) 3) ∈ invariantSetI1 := by
    rw [mem_invariantSetI1_iff, (q4Seq_eval gamma aStar aStar).2.1,
      (q4Seq_eval gamma aStar aStar).2.2.2.1]
    exact ⟨rfl, rfl, rfl⟩
  have hti_of_tp : ∀ {μ : MeasureTheory.Measure (V → ℤ)},
      IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4
        (q4Seq gamma aStar aStar) (q4Seq gamma aStar aStar) μ →
      IsQPeriodicTIGibbsMeasure T x₀ (q4Activity lam gamma) 4 (q4Seq gamma aStar aStar) μ :=
    fun hμ ↦ by
      rw [isQPeriodicTwoPeriodicGibbsMeasure_def] at hμ
      simp only [ite_self] at hμ
      rw [isQPeriodicTIGibbsMeasure_def, hdeg]
      exact ⟨hti_star, hsp4_star, hμ.2.2⟩
  obtain ⟨μ₀, ⟨hμ₀_tp, hμ₀_n, hμ₀_t⟩, hμ₀_u⟩ := hex_pair hz_star hper_star
  refine ⟨aStar, haStar_pos, haStar_fix, hI1_star,
    ⟨μ₀, ⟨hμ₀_tp, hti_of_tp hμ₀_tp, hμ₀_n, hμ₀_t⟩,
      fun μ' ⟨h1, _, h3, h4⟩ ↦ hμ₀_u μ' ⟨h1, h3, h4⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro z μ hμ hmemI1
    rw [isQPeriodicTIGibbsMeasure_def, hdeg] at hμ
    obtain ⟨hz_tp, hper_tp⟩ := tiBoundaryLaw_iff_diagonal_twoPeriodic.1 ⟨hμ.1, hμ.2.1⟩
    have hmemI3 : (z 1, z 3, z 1, z 3) ∈ invariantSetI3 := by
      rw [mem_invariantSetI1_iff] at hmemI1
      rw [mem_invariantSetI3_iff]; exact ⟨hmemI1.2.2, hmemI1.2.1⟩
    obtain ⟨hz_eq, _⟩ := (hI3 z z).1 ⟨hz_tp, hper_tp, hmemI3⟩
    subst hz_eq
    refine ⟨rfl, ?_, hμ.2.2.measure_univ_eq_top_of_ti_periodic hlam_pos hμ.1 hμ.2.1⟩
    rw [isQPeriodicTwoPeriodicGibbsMeasure_def, hdeg]
    simp only [ite_self]
    exact ⟨hz_tp, hper_tp, hμ.2.2⟩
  · intro z zt μ hμ hmemI3
    have hμ' := hμ
    rw [isQPeriodicTwoPeriodicGibbsMeasure_def, hdeg] at hμ
    obtain ⟨h1, h2⟩ := (hI3 z zt).1 ⟨hμ.1, hμ.2.1, hmemI3⟩
    subst h1; subst h2
    exact ⟨rfl, rfl, hti_of_tp hμ',
      hμ.2.2.measure_univ_eq_top_of_twoPeriodicTree_periodic hT hlam_pos hμ.1 hμ.2.1⟩
  · intro hlam_ge z zt μ hμ hmemI4
    have hμ' := hμ
    rw [isQPeriodicTwoPeriodicGibbsMeasure_def, hdeg] at hμ
    obtain ⟨h1, h2⟩ := (hI4_ge hlam_ge z zt).1 ⟨hμ.1, hμ.2.1, hmemI4⟩
    subst h1; subst h2
    exact ⟨rfl, rfl, hti_of_tp hμ',
      hμ.2.2.measure_univ_eq_top_of_twoPeriodicTree_periodic hT hlam_pos hμ.1 hμ.2.1⟩
  · intro hlam_lt
    obtain ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, _, hne12, _, _, hiff⟩ := hI4_lt hlam_lt
    obtain ⟨hz12, hper12, _⟩ :=
      (hiff (q4Seq gamma a₁ a₁) (q4Seq gamma a₂ a₂)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨hz21, hper21, _⟩ :=
      (hiff (q4Seq gamma a₂ a₂) (q4Seq gamma a₁ a₁)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    obtain ⟨μ₁, hμ₁, hμ₁_u⟩ := hex_pair hz12 hper12
    obtain ⟨μ₂, hμ₂, hμ₂_u⟩ := hex_pair hz21 hper21
    have hcyl1 : ∀ {a b : ℝ} {μ : MeasureTheory.Measure (V → ℤ)},
        IsTwoPeriodicTreeBoundaryLaw k (q4Activity lam gamma)
          (q4Seq gamma a a) (q4Seq gamma b b) →
        IsQPeriodicTwoPeriodicGibbsMeasure T x₀ (q4Activity lam gamma) 4
          (q4Seq gamma a a) (q4Seq gamma b b) μ →
        μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 0}) = 1 →
        μ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) =
          ENNReal.ofReal (lam * ((1 + gamma + b) / (2 * b)) ^ (k + 1)) := by
      intro a b μ htp hqp hnorm
      have hg := ((isQPeriodicTwoPeriodicGibbsMeasure_def T x₀ _ 4 _ _ μ).1 hqp).2.2
      have h := hg.cylinder_singleton_one_of_twoPeriodicTree hT hlam_pos htp hnorm
      have hact1 : q4Activity lam gamma 1 = lam := by norm_num [q4Activity_apply]
      have hs0 := (q4Seq_eval gamma b b).1
      have hs1 := (q4Seq_eval gamma b b).2.1
      have hs2 := (q4Seq_eval gamma b b).2.2.1
      have hsm1 : q4Seq gamma b b (-1) = b := by norm_num [q4Seq_apply]
      rw [h, hact1, hs0, hs1, hs2, hsm1]; congr 2; congr 1; ring
    have hc0 := hcyl1 hz_star hμ₀_tp hμ₀_n
    have hc1 := hcyl1 hz12 hμ₁.1 hμ₁.2.1
    have hc2 := hcyl1 hz21 hμ₂.1 hμ₂.2.1
    have hanti_val : ∀ {u v : ℝ}, 0 < u → u < v →
        ENNReal.ofReal (lam * ((1 + gamma + v) / (2 * v)) ^ (k + 1)) <
          ENNReal.ofReal (lam * ((1 + gamma + u) / (2 * u)) ^ (k + 1)) := by
      intro u v hu huv
      have hv : 0 < v := lt_trans hu huv
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (mul_lt_mul_of_pos_left ?_ hlam)
      refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 0 < 1 + gamma := by linarith
      nlinarith
    have h1_lt_0 : μ₁ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) <
        μ₀ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) := by
      rw [hc1, hc0]; exact hanti_val haStar_pos ha₂_gt
    have h0_lt_2 : μ₀ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) <
        μ₂ (MeasureTheory.cylinder {x₀} {fun _ ↦ 1}) := by
      rw [hc0, hc2]; exact hanti_val ha₁_pos ha₁_lt
    refine ⟨a₁, a₂, ha₁_pos, ha₁_lt, ha₂_gt, hne12,
      ⟨μ₀, μ₁, μ₂,
        fun h ↦ (ne_of_lt h1_lt_0) (congrArg (· (MeasureTheory.cylinder {x₀} {fun _ ↦ 1})) h).symm,
        fun h ↦ (ne_of_lt h0_lt_2) (congrArg (· (MeasureTheory.cylinder {x₀} {fun _ ↦ 1})) h),
        fun h ↦ (ne_of_lt (lt_trans h1_lt_0 h0_lt_2))
          (congrArg (· (MeasureTheory.cylinder {x₀} {fun _ ↦ 1})) h),
        hti_of_tp hμ₀_tp,
        fun μ ↦ ⟨fun h ↦ hμ₀_u μ h, fun h ↦ h ▸ ⟨hμ₀_tp, hμ₀_n, hμ₀_t⟩⟩,
        fun μ ↦ ⟨fun h ↦ hμ₁_u μ h, fun h ↦ h ▸ hμ₁⟩,
        fun μ ↦ ⟨fun h ↦ hμ₂_u μ h, fun h ↦ h ▸ hμ₂⟩⟩,
      fun {z zt μ} hμ hmemI4 ↦ ?_⟩
    rw [isQPeriodicTwoPeriodicGibbsMeasure_def, hdeg] at hμ
    exact ⟨(hiff z zt).1 ⟨hμ.1, hμ.2.1, hmemI4⟩,
      hμ.2.2.measure_univ_eq_top_of_twoPeriodicTree_periodic hT hlam_pos hμ.1 hμ.2.1⟩

end Papers.arxiv_2307_03432
