module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01918.PrpsWCond1Model

import Mathlib.Probability.Independence.Integration

/-!
# Rademacher Cross-Row Tail Lower Bound for the PRPS `hW_cond1` Counterexample

Defines the normalized negative-control and non-control cross-row variables `wCeZc` and
`wCeZd = (1/4) ∑_{r < 16} wCeBlk r`, proves `Finset` second- and fourth-moment bounds for
Rademacher sums (`E[B_r^2] = 1, E[B_r^4] ≤ 3`, `E[Z_c^2] = E[Z_d^2] = 1`), and establishes the
constant-order joint tail lower bound:
`rademacherArrayMeasure.real {ω | (-2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0) ∧ 2 * √3 ≤ wCeZd q ω}
  ≥ (3 / 8) * (1 / 96)^16`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2310_01918

section TailDefinitions

private lemma wCeNc_eq (q : ℕ) : wCeNc q = 16 * (q + 2) ^ 4 := rfl
private lemma wCeNd_eq (q : ℕ) : wCeNd q = 16 * (q + 2) ^ 4 := rfl
private lemma wCeN_eq (q : ℕ) : wCeN q = wCeNc q + wCeNd q := rfl

/-- Cross-row Rademacher product `α_{0 j} α_{1 j}` on coordinate `(0, 0, j)` and `(0, 1, j)`. -/
def wCeProd (q : ℕ) (ω : RademacherArraySpace) (j : Fin (wCeN q)) : ℝ :=
  ω (0, 0, j.1) * ω (0, 1, j.1)

lemma wCeProd_def (q : ℕ) (ω : RademacherArraySpace) (j : Fin (wCeN q)) :
    wCeProd q ω j = ω (0, 0, j.1) * ω (0, 1, j.1) := by rfl

/-- Normalized negative-control cross-row sum `Z_c = (4 (q+2)^2)⁻¹ ∑_{j < n_c} α_{0 j} α_{1 j}`. -/
noncomputable def wCeZc (q : ℕ) (ω : RademacherArraySpace) : ℝ :=
  (4 * (q + 2 : ℝ) ^ 2)⁻¹ *
    ∑ j : Fin (wCeNc q), wCeProd q ω ⟨j.1, lt_of_lt_of_le j.2 (wCeNc_le_N q)⟩

lemma wCeZc_def (q : ℕ) (ω : RademacherArraySpace) :
    wCeZc q ω = (4 * (q + 2 : ℝ) ^ 2)⁻¹ *
      ∑ j : Fin (wCeNc q), wCeProd q ω ⟨j.1, lt_of_lt_of_le j.2 (wCeNc_le_N q)⟩ := by rfl

/-- Normalized `r`-th non-control block sum `B_r` (`r < 16`, block length `(q+2)^4`). -/
noncomputable def wCeBlk (q : ℕ) (r : Fin 16) (ω : RademacherArraySpace) : ℝ :=
  ((q + 2 : ℝ) ^ 2)⁻¹ *
    ∑ s : Fin ((q + 2) ^ 4),
      wCeProd q ω ⟨wCeNc q + (r.1 * (q + 2) ^ 4 + s.1), by
        have hr := r.2; have hs := s.2
        rw [wCeN_eq, wCeNd_eq]
        have h1 : r.1 * (q + 2) ^ 4 + s.1 < (r.1 + 1) * (q + 2) ^ 4 := by
          rw [add_mul, one_mul]; omega
        have h2 : (r.1 + 1) * (q + 2) ^ 4 ≤ 16 * (q + 2) ^ 4 :=
          Nat.mul_le_mul_right _ (by omega)
        omega⟩

lemma wCeBlk_def (q : ℕ) (r : Fin 16) (ω : RademacherArraySpace) :
    wCeBlk q r ω = ((q + 2 : ℝ) ^ 2)⁻¹ *
      ∑ s : Fin ((q + 2) ^ 4),
        wCeProd q ω ⟨wCeNc q + (r.1 * (q + 2) ^ 4 + s.1), by
          have hr := r.2; have hs := s.2
          rw [wCeN_eq, wCeNd_eq]
          have h1 : r.1 * (q + 2) ^ 4 + s.1 < (r.1 + 1) * (q + 2) ^ 4 := by
            rw [add_mul, one_mul]; omega
          have h2 : (r.1 + 1) * (q + 2) ^ 4 ≤ 16 * (q + 2) ^ 4 :=
            Nat.mul_le_mul_right _ (by omega)
          omega⟩ := by rfl

/-- Normalized non-control cross-row sum `Z_d = (1/4) ∑_{r < 16} B_r`. -/
noncomputable def wCeZd (q : ℕ) (ω : RademacherArraySpace) : ℝ :=
  (1 / 4 : ℝ) * ∑ r : Fin 16, wCeBlk q r ω

lemma wCeZd_def (q : ℕ) (ω : RademacherArraySpace) :
    wCeZd q ω = (1 / 4 : ℝ) * ∑ r : Fin 16, wCeBlk q r ω := by rfl

end TailDefinitions

section MomentHelpers

private lemma rademacher_finset_sum_moments {ι : Type*}
    {Y : ι → RademacherArraySpace → ℝ} (hY_indep : iIndepFun Y rademacherArrayMeasure)
    (hY_meas : ∀ a, Measurable (Y a))
    (hY_sq : ∀ a, ∀ᵐ ω ∂rademacherArrayMeasure, (Y a ω) ^ 2 = 1)
    (hY_mean : ∀ a, ∫ ω, Y a ω ∂rademacherArrayMeasure = 0) (T : Finset ι) :
    Measurable (fun ω ↦ ∑ a ∈ T, Y a ω) ∧
      (∀ p : ℕ, Integrable (fun ω ↦ (∑ a ∈ T, Y a ω) ^ p) rademacherArrayMeasure) ∧
      ∫ ω, (∑ a ∈ T, Y a ω) ^ 2 ∂rademacherArrayMeasure = (T.card : ℝ) ∧
      ∫ ω, (∑ a ∈ T, Y a ω) ^ 4 ∂rademacherArrayMeasure ≤ 3 * (T.card : ℝ) ^ 2 := by
  classical
  have hY_abs : ∀ a, ∀ᵐ ω ∂rademacherArrayMeasure, |Y a ω| ≤ 1 := fun a ↦
    (hY_sq a).mono fun ω hω ↦ abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hY_int : ∀ a (k : ℕ), Integrable (fun ω ↦ (Y a ω) ^ k) rademacherArrayMeasure :=
    fun a k ↦ Integrable.of_bound ((hY_meas a).pow_const k).aestronglyMeasurable 1 <|
      (hY_abs a).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hω
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨measurable_const, fun p ↦ by simp, by simp, by simp⟩
  | @insert a T haT ih =>
    obtain ⟨hS_meas, hS_int, hS_sq, hS_4⟩ := ih
    let S : RademacherArraySpace → ℝ := fun ω ↦ ∑ x ∈ T, Y x ω
    have hsum_pt : ∀ ω, ∑ x ∈ insert a T, Y x ω = S ω + Y a ω := fun ω ↦ by
      rw [Finset.sum_insert haT]; ring
    have hsum_eq : (fun ω ↦ ∑ x ∈ insert a T, Y x ω) = fun ω ↦ S ω + Y a ω := funext hsum_pt
    have hins_meas : Measurable (fun ω ↦ S ω + Y a ω) := hS_meas.add (hY_meas a)
    have hS_ae_bd : ∀ᵐ ω ∂rademacherArrayMeasure, |S ω| ≤ (T.card : ℝ) := by
      have hae : ∀ᵐ ω ∂rademacherArrayMeasure, ∀ x ∈ T, |Y x ω| ≤ 1 :=
        (ae_ball_iff T.countable_toSet).mpr fun x _ ↦ hY_abs x
      refine hae.mono fun ω hω ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x ∈ T, |Y x ω| ≤ ∑ _x ∈ T, (1 : ℝ) := Finset.sum_le_sum fun x hx ↦ hω x hx
        _ = (T.card : ℝ) := by simp
    have hprod_int : ∀ k m : ℕ,
        Integrable (fun ω ↦ (S ω) ^ k * (Y a ω) ^ m) rademacherArrayMeasure := fun k m ↦ by
      refine Integrable.of_bound
        (((hS_meas.pow_const k).mul ((hY_meas a).pow_const m)).aestronglyMeasurable)
        ((T.card : ℝ) ^ k) ?_
      filter_upwards [hS_ae_bd, hY_abs a] with ω hSω hYω
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
      have h1 : |S ω| ^ k ≤ (T.card : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg _) hSω k
      have h2 : |Y a ω| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) hYω
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (mul_one _)
    have hins_int : ∀ p : ℕ,
        Integrable (fun ω ↦ (∑ x ∈ insert a T, Y x ω) ^ p) rademacherArrayMeasure := fun p ↦ by
      refine Integrable.of_bound ((hsum_eq ▸ hins_meas).pow_const p).aestronglyMeasurable
        (((T.card : ℝ) + 1) ^ p) ?_
      filter_upwards [hS_ae_bd, hY_abs a] with ω hSω hYω
      rw [Real.norm_eq_abs, abs_pow, hsum_pt]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add hSω hYω)) p
    have hind : IndepFun S (Y a) rademacherArrayMeasure := by
      have hdisj : Disjoint T {a} := Finset.disjoint_singleton_right.mpr haT
      have hfin := hY_indep.indepFun_finset T {a} hdisj hY_meas
      let φ : (T → ℝ) → ℝ := fun v ↦ ∑ x : T, v x
      let ψ : (({a} : Finset ι) → ℝ) → ℝ := fun v ↦ v ⟨a, Finset.mem_singleton_self a⟩
      have hφ : Measurable φ := Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
      have hψ : Measurable ψ := measurable_pi_apply _
      have hcomp := hfin.comp hφ hψ
      have h1 : (φ ∘ fun ω (x : T) ↦ Y x.1 ω) = S := by
        ext ω; dsimp [φ, S]; exact Finset.sum_attach T (fun x ↦ Y x ω)
      have h2 : (ψ ∘ fun ω (x : ({a} : Finset ι)) ↦ Y x.1 ω) = Y a := by ext ω; simp [ψ]
      rwa [h1, h2] at hcomp
    have hYa2 : ∫ ω, (Y a ω) ^ 2 ∂rademacherArrayMeasure = 1 := by
      rw [integral_congr_ae (hY_sq a)]; simp
    have hYa3 : ∫ ω, (Y a ω) ^ 3 ∂rademacherArrayMeasure = 0 := by
      have hae : (fun ω ↦ (Y a ω) ^ 3) =ᵐ[rademacherArrayMeasure] Y a :=
        (hY_sq a).mono fun ω hω ↦ by dsimp only; calc (Y a ω) ^ 3 = (Y a ω) ^ 2 * Y a ω := by ring
          _ = 1 * Y a ω := by rw [hω]
          _ = Y a ω := one_mul _
      rw [integral_congr_ae hae, hY_mean a]
    have hYa4 : ∫ ω, (Y a ω) ^ 4 ∂rademacherArrayMeasure = 1 := by
      have hae : (fun ω ↦ (Y a ω) ^ 4) =ᵐ[rademacherArrayMeasure] fun _ ↦ (1 : ℝ) :=
        (hY_sq a).mono fun ω hω ↦ by dsimp only; calc (Y a ω) ^ 4 = ((Y a ω) ^ 2) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [hω]
          _ = 1 := one_pow 2
      rw [integral_congr_ae hae]; simp
    have hcross : ∀ k m : ℕ, ∫ ω, (S ω) ^ k * (Y a ω) ^ m ∂rademacherArrayMeasure =
        (∫ ω, (S ω) ^ k ∂rademacherArrayMeasure) * (∫ ω, (Y a ω) ^ m ∂rademacherArrayMeasure) :=
      fun k m ↦ ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
        (hind.comp (measurable_id.pow_const k) (measurable_id.pow_const m))
        (hS_meas.pow_const k).aestronglyMeasurable ((hY_meas a).pow_const m).aestronglyMeasurable
    have hS_sq' : ∫ ω, (S ω) ^ 2 ∂rademacherArrayMeasure = (T.card : ℝ) := hS_sq
    have hS_4' : ∫ ω, (S ω) ^ 4 ∂rademacherArrayMeasure ≤ 3 * (T.card : ℝ) ^ 2 := hS_4
    have hsq_pt : ∀ ω, (∑ x ∈ insert a T, Y x ω) ^ 2 =
        (S ω) ^ 2 + (2 * (S ω * Y a ω) + (Y a ω) ^ 2) := fun ω ↦ by rw [hsum_pt]; ring
    have hsq_int : ∫ ω, (∑ x ∈ insert a T, Y x ω) ^ 2 ∂rademacherArrayMeasure =
        ((insert a T).card : ℝ) := by
      simp_rw [hsq_pt]
      have i0 : Integrable (fun ω ↦ (S ω) ^ 2) rademacherArrayMeasure := hS_int 2
      have i1 : Integrable (fun ω ↦ 2 * (S ω * Y a ω)) rademacherArrayMeasure :=
        (hprod_int 1 1).const_mul 2 |>.congr (ae_of_all _ fun ω ↦ by simp)
      have i2 : Integrable (fun ω ↦ (Y a ω) ^ 2) rademacherArrayMeasure := hY_int a 2
      have i12 : Integrable (fun ω ↦ 2 * (S ω * Y a ω) + (Y a ω) ^ 2) rademacherArrayMeasure :=
        i1.add i2
      rw [integral_add i0 i12, integral_add i1 i2, integral_const_mul,
        show (fun ω ↦ S ω * Y a ω) = fun ω ↦ (S ω) ^ 1 * (Y a ω) ^ 1 by ext ω; simp,
        hcross 1 1]
      simp_rw [pow_one]
      rw [hY_mean a, mul_zero, mul_zero, zero_add, hS_sq', hYa2,
        Finset.card_insert_of_notMem haT, Nat.cast_add, Nat.cast_one]
    have h4_pt : ∀ ω, (∑ x ∈ insert a T, Y x ω) ^ 4 =
        (S ω) ^ 4 + (4 * (S ω ^ 3 * Y a ω) + (6 * (S ω ^ 2 * Y a ω ^ 2) +
          (4 * (S ω * Y a ω ^ 3) + Y a ω ^ 4))) := fun ω ↦ by rw [hsum_pt]; ring
    have h4_int : ∫ ω, (∑ x ∈ insert a T, Y x ω) ^ 4 ∂rademacherArrayMeasure ≤
        3 * ((insert a T).card : ℝ) ^ 2 := by
      have i0 : Integrable (fun ω ↦ (S ω) ^ 4) rademacherArrayMeasure := hS_int 4
      have i1 : Integrable (fun ω ↦ 4 * (S ω ^ 3 * Y a ω)) rademacherArrayMeasure :=
        (hprod_int 3 1).const_mul 4 |>.congr (ae_of_all _ fun ω ↦ by simp)
      have i2 : Integrable (fun ω ↦ 6 * (S ω ^ 2 * Y a ω ^ 2)) rademacherArrayMeasure :=
        (hprod_int 2 2).const_mul 6
      have i3 : Integrable (fun ω ↦ 4 * (S ω * Y a ω ^ 3)) rademacherArrayMeasure :=
        (hprod_int 1 3).const_mul 4 |>.congr (ae_of_all _ fun ω ↦ by simp)
      have i4 : Integrable (fun ω ↦ Y a ω ^ 4) rademacherArrayMeasure := hY_int a 4
      have i34 : Integrable (fun ω ↦ 4 * (S ω * Y a ω ^ 3) + Y a ω ^ 4) rademacherArrayMeasure :=
        i3.add i4
      have i234 : Integrable (fun ω ↦ 6 * (S ω ^ 2 * Y a ω ^ 2) +
          (4 * (S ω * Y a ω ^ 3) + Y a ω ^ 4)) rademacherArrayMeasure := i2.add i34
      have i1234 : Integrable (fun ω ↦ 4 * (S ω ^ 3 * Y a ω) + (6 * (S ω ^ 2 * Y a ω ^ 2) +
          (4 * (S ω * Y a ω ^ 3) + Y a ω ^ 4))) rademacherArrayMeasure := i1.add i234
      simp_rw [h4_pt]
      rw [integral_add i0 i1234, integral_add i1 i234, integral_add i2 i34,
        integral_add i3 i4, integral_const_mul, integral_const_mul, integral_const_mul,
        show (fun ω ↦ S ω ^ 3 * Y a ω) = fun ω ↦ S ω ^ 3 * Y a ω ^ 1 by ext ω; simp,
        show (fun ω ↦ S ω * Y a ω ^ 3) = fun ω ↦ S ω ^ 1 * Y a ω ^ 3 by ext ω; simp,
        hcross 3 1, hcross 2 2, hcross 1 3]
      simp_rw [pow_one]
      rw [hY_mean a, hYa2, hYa3, hYa4,
        mul_zero, mul_zero, mul_zero, mul_zero, zero_add, zero_add, mul_one, hS_sq']
      rw [Finset.card_insert_of_notMem haT, Nat.cast_add, Nat.cast_one]
      nlinarith
    exact ⟨hsum_eq ▸ hins_meas, hins_int, hsq_int, h4_int⟩

private lemma wCeProd_indep (q : ℕ) :
    iIndepFun (fun j : Fin (wCeN q) ↦ fun ω ↦ wCeProd q ω j) rademacherArrayMeasure := by
  let S : Fin (wCeN q) → Finset (ℕ × ℕ × ℕ) := fun j ↦ {(0, 0, j.1), (0, 1, j.1)}
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with hx2 | hx2 <;>
        exact hne (Fin.ext (congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) hx2))
  let φ : ∀ j : Fin (wCeN q), (S j → ℝ) → ℝ := fun j v ↦
    v ⟨(0, 0, j.1), by simp [S]⟩ * v ⟨(0, 1, j.1), by simp [S]⟩
  have hφ : ∀ j, Measurable (φ j) := fun j ↦ (measurable_pi_apply _).mul (measurable_pi_apply _)
  have hind := iIndepFun_finset_blocks hdisj hφ
  have heq : (fun j ω ↦ φ j fun x : S j ↦ ω x.1) = fun j ω ↦ wCeProd q ω j := by
    ext j ω; simp [φ, wCeProd_def]
  exact heq ▸ hind

private lemma wCeProd_props (q : ℕ) (j : Fin (wCeN q)) :
    Measurable (fun ω ↦ wCeProd q ω j) ∧
      (∀ᵐ ω ∂rademacherArrayMeasure, (wCeProd q ω j) ^ 2 = 1) ∧
      ∫ ω, wCeProd q ω j ∂rademacherArrayMeasure = 0 := by
  have hm : Measurable (fun ω : RademacherArraySpace ↦ wCeProd q ω j) := by
    simp_rw [wCeProd_def]; exact (measurable_pi_apply _).mul (measurable_pi_apply _)
  have hsq : ∀ᵐ ω ∂rademacherArrayMeasure, (wCeProd q ω j) ^ 2 = 1 := by
    have h0 := ae_sq_rademacherMatrixSlice_eq_one 0 2 (wCeN q) 0 j
    have h1 := ae_sq_rademacherMatrixSlice_eq_one 0 2 (wCeN q) 1 j
    filter_upwards [h0, h1] with ω ha hb
    simp only [rademacherMatrixSlice_apply, Fin.val_zero, Fin.val_one] at ha hb
    rw [wCeProd_def, mul_pow, ha, hb, mul_one]
  have hindAll : iIndepFun (fun idx (ω : RademacherArraySpace) ↦ ω idx) rademacherArrayMeasure :=
    rademacherArrayMeasure_def ▸
      iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hne : ((0, 0, j.1) : ℕ × ℕ × ℕ) ≠ (0, 1, j.1) := by simp
  have hint : ∀ a : Fin 2,
      ∫ ω : RademacherArraySpace, ω (0, a.1, j.1) ∂rademacherArrayMeasure = 0 :=
    fun a ↦ by
      have hid := identDistrib_rademacher_eval (0, a.1, j.1)
      have heq := hid.integral_eq
      simpa only [id_eq, TauCeti.Probability.integral_id_rademacherMeasure] using heq
  have h0 : ∫ ω : RademacherArraySpace, ω (0, 0, j.1) ∂rademacherArrayMeasure = 0 := by
    simpa only [Fin.val_zero] using hint 0
  have hmean : ∫ ω, wCeProd q ω j ∂rademacherArrayMeasure = 0 := by
    simp_rw [wCeProd_def]
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
        (hindAll.indepFun hne) (measurable_pi_apply _).aestronglyMeasurable
        (measurable_pi_apply _).aestronglyMeasurable, h0, zero_mul]
  exact ⟨hm, hsq, hmean⟩

lemma wCeZd_eq_sum_nonControl (q : ℕ) (ω : RademacherArraySpace) :
    wCeZd q ω = (4 * (q + 2 : ℝ) ^ 2)⁻¹ *
      ∑ k : Fin (wCeNd q), wCeProd q ω ⟨wCeNc q + k.1, by
        have := k.2; rw [wCeN_eq]; omega⟩ := by
  rw [wCeZd_def]
  simp_rw [wCeBlk_def, ← Finset.mul_sum]
  rw [← mul_assoc, show (1 / 4 : ℝ) * ((q + 2 : ℝ) ^ 2)⁻¹ = (4 * (q + 2 : ℝ) ^ 2)⁻¹ by
    rw [one_div, ← mul_inv, mul_comm]]
  congr 1
  let m : ℕ := (q + 2) ^ 4
  have hm : 0 < m := by positivity
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun (p : Fin 16 × Fin m) _ ↦
      (⟨p.1.1 * m + p.2.1, by
        have h1 := p.1.2; have h2 := p.2.2; rw [wCeNd_eq]; dsimp [m] at h2 ⊢
        nlinarith⟩ : Fin (wCeNd q)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ _ p₂ _ h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv
      have hdiv : (m * p₁.1.1 + p₁.2.1) / m = (m * p₂.1.1 + p₂.2.1) / m := by
        simpa only [mul_comm m] using congrArg (· / m) hv
      have hmod : (m * p₁.1.1 + p₁.2.1) % m = (m * p₂.1.1 + p₂.2.1) % m := by
        simpa only [mul_comm m] using congrArg (· % m) hv
      rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt p₁.2.2,
        Nat.div_eq_of_lt p₂.2.2] at hdiv
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.2,
        Nat.mod_eq_of_lt p₂.2.2] at hmod
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext hmod))
    (fun k _ ↦ by
      have hk_div : k.1 / m < 16 := by
        have hk2 : k.1 < m * 16 := by
          have hk1 := k.2.trans_eq (wCeNd_eq q); dsimp [m]; linarith
        exact Nat.div_lt_of_lt_mul hk2
      refine ⟨(⟨k.1 / m, hk_div⟩, ⟨k.1 % m, Nat.mod_lt _ hm⟩), Finset.mem_univ _, Fin.ext ?_⟩
      dsimp; rw [mul_comm, Nat.div_add_mod])
    (fun _ _ ↦ by rfl)

lemma wCe_tail_moments (q : ℕ) (r : Fin 16) :
    Measurable (wCeZc q) ∧ Measurable (wCeBlk q r) ∧ Measurable (wCeZd q) ∧
      Integrable (fun ω ↦ (wCeZc q ω) ^ 2) rademacherArrayMeasure ∧
      Integrable (fun ω ↦ (wCeBlk q r ω) ^ 2) rademacherArrayMeasure ∧
      Integrable (fun ω ↦ (wCeBlk q r ω) ^ 4) rademacherArrayMeasure ∧
      Integrable (fun ω ↦ (wCeZd q ω) ^ 2) rademacherArrayMeasure ∧
      ∫ ω, (wCeZc q ω) ^ 2 ∂rademacherArrayMeasure = 1 ∧
      ∫ ω, (wCeBlk q r ω) ^ 2 ∂rademacherArrayMeasure = 1 ∧
      ∫ ω, (wCeBlk q r ω) ^ 4 ∂rademacherArrayMeasure ≤ 3 ∧
      ∫ ω, (wCeZd q ω) ^ 2 ∂rademacherArrayMeasure = 1 := by
  have hq : (q + 2 : ℝ) ≠ 0 := by positivity
  let fC : Fin (wCeNc q) → Fin (wCeN q) := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 (wCeNc_le_N q)⟩
  have hTc_inj : Function.Injective fC := fun _ _ h ↦ Fin.ext (by simpa [fC] using h)
  let Tc : Finset (Fin (wCeN q)) := Finset.univ.image fC
  have hTc_card : Tc.card = wCeNc q := by
    rw [Finset.card_image_of_injective _ hTc_inj, Finset.card_univ, Fintype.card_fin]
  have hTc_sum : ∀ ω, (∑ j : Fin (wCeNc q), wCeProd q ω (fC j)) =
      ∑ x ∈ Tc, wCeProd q ω x := fun ω ↦ (Finset.sum_image fun _ _ _ _ h ↦ hTc_inj h).symm
  obtain ⟨hmC, hiC, h2C, _⟩ := rademacher_finset_sum_moments (wCeProd_indep q)
    (fun j ↦ (wCeProd_props q j).1) (fun j ↦ (wCeProd_props q j).2.1)
    (fun j ↦ (wCeProd_props q j).2.2) Tc
  let Td : Finset (Fin (wCeN q)) := Finset.univ.image fun k : Fin (wCeNd q) ↦
    ⟨wCeNc q + k.1, by have := k.2; rw [wCeN_eq]; omega⟩
  have hTd_inj : Function.Injective (fun k : Fin (wCeNd q) ↦
      (⟨wCeNc q + k.1, by have := k.2; rw [wCeN_eq]; omega⟩ :
        Fin (wCeN q))) := fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hTd_card : Td.card = wCeNd q := by
    rw [Finset.card_image_of_injective _ hTd_inj, Finset.card_univ, Fintype.card_fin]
  have hTd_sum : ∀ ω, (∑ k : Fin (wCeNd q), wCeProd q ω ⟨wCeNc q + k.1, by
        have := k.2; rw [wCeN_eq]; omega⟩) =
      ∑ x ∈ Td, wCeProd q ω x := fun ω ↦ by
    symm; exact Finset.sum_image fun _ _ _ _ h ↦ hTd_inj h
  obtain ⟨hmD, hiD, h2D, _⟩ := rademacher_finset_sum_moments (wCeProd_indep q)
    (fun j ↦ (wCeProd_props q j).1) (fun j ↦ (wCeProd_props q j).2.1)
    (fun j ↦ (wCeProd_props q j).2.2) Td
  let Tb : Finset (Fin (wCeN q)) := Finset.univ.image fun s : Fin ((q + 2) ^ 4) ↦
    ⟨wCeNc q + (r.1 * (q + 2) ^ 4 + s.1), by
      have hr := r.2; have hs := s.2; rw [wCeN_eq, wCeNd_eq]
      have h1 : r.1 * (q + 2) ^ 4 + s.1 < (r.1 + 1) * (q + 2) ^ 4 := by
        rw [add_mul, one_mul]; omega
      have h2 : (r.1 + 1) * (q + 2) ^ 4 ≤ 16 * (q + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
      omega⟩
  have hTb_inj : Function.Injective (fun s : Fin ((q + 2) ^ 4) ↦
      (⟨wCeNc q + (r.1 * (q + 2) ^ 4 + s.1), by
        have hr := r.2; have hs := s.2; rw [wCeN_eq, wCeNd_eq]
        have h1 : r.1 * (q + 2) ^ 4 + s.1 < (r.1 + 1) * (q + 2) ^ 4 := by
          rw [add_mul, one_mul]; omega
        have h2 : (r.1 + 1) * (q + 2) ^ 4 ≤ 16 * (q + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
        omega⟩ : Fin (wCeN q))) := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hTb_card : Tb.card = (q + 2) ^ 4 := by
    rw [Finset.card_image_of_injective _ hTb_inj, Finset.card_univ, Fintype.card_fin]
  have hTb_sum : ∀ ω, (∑ s : Fin ((q + 2) ^ 4),
      wCeProd q ω ⟨wCeNc q + (r.1 * (q + 2) ^ 4 + s.1), by
        have hr := r.2; have hs := s.2; rw [wCeN_eq, wCeNd_eq]
        have h1 : r.1 * (q + 2) ^ 4 + s.1 < (r.1 + 1) * (q + 2) ^ 4 := by
          rw [add_mul, one_mul]; omega
        have h2 : (r.1 + 1) * (q + 2) ^ 4 ≤ 16 * (q + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
        omega⟩) = ∑ x ∈ Tb, wCeProd q ω x := fun ω ↦ by
    symm; exact Finset.sum_image fun _ _ _ _ h ↦ hTb_inj h
  obtain ⟨hmB, hiB, h2B, h4B⟩ := rademacher_finset_sum_moments (wCeProd_indep q)
    (fun j ↦ (wCeProd_props q j).1) (fun j ↦ (wCeProd_props q j).2.1)
    (fun j ↦ (wCeProd_props q j).2.2) Tb
  have hZc_eq : wCeZc q = fun ω ↦ (4 * (q + 2 : ℝ) ^ 2)⁻¹ * ∑ x ∈ Tc, wCeProd q ω x := by
    ext ω; rw [wCeZc_def]; exact congrArg _ (hTc_sum ω)
  have hBlk_eq : wCeBlk q r = fun ω ↦ ((q + 2 : ℝ) ^ 2)⁻¹ * ∑ x ∈ Tb, wCeProd q ω x := by
    ext ω; rw [wCeBlk_def]; exact congrArg _ (hTb_sum ω)
  have hZd_eq : wCeZd q = fun ω ↦ (4 * (q + 2 : ℝ) ^ 2)⁻¹ * ∑ x ∈ Td, wCeProd q ω x := by
    ext ω; rw [wCeZd_eq_sum_nonControl]; exact congrArg _ (hTd_sum ω)
  have hmZc : Measurable (wCeZc q) := hZc_eq ▸ measurable_const.mul hmC
  have hmBlk : Measurable (wCeBlk q r) := hBlk_eq ▸ measurable_const.mul hmB
  have hmZd : Measurable (wCeZd q) := hZd_eq ▸ measurable_const.mul hmD
  have hZc_sq_eq : (fun ω ↦ (wCeZc q ω) ^ 2) =
      fun ω ↦ ((4 * (q + 2 : ℝ) ^ 2)⁻¹ ^ 2) * (∑ x ∈ Tc, wCeProd q ω x) ^ 2 := by
    ext ω; rw [hZc_eq, mul_pow]
  have hZd_sq_eq : (fun ω ↦ (wCeZd q ω) ^ 2) =
      fun ω ↦ ((4 * (q + 2 : ℝ) ^ 2)⁻¹ ^ 2) * (∑ x ∈ Td, wCeProd q ω x) ^ 2 := by
    ext ω; rw [hZd_eq, mul_pow]
  have hB_sq_eq : (fun ω ↦ (wCeBlk q r ω) ^ 2) =
      fun ω ↦ (((q + 2 : ℝ) ^ 2)⁻¹ ^ 2) * (∑ x ∈ Tb, wCeProd q ω x) ^ 2 := by
    ext ω; rw [hBlk_eq, mul_pow]
  have hB_4_eq : (fun ω ↦ (wCeBlk q r ω) ^ 4) =
      fun ω ↦ (((q + 2 : ℝ) ^ 2)⁻¹ ^ 4) * (∑ x ∈ Tb, wCeProd q ω x) ^ 4 := by
    ext ω; rw [hBlk_eq, mul_pow]
  refine ⟨hmZc, hmBlk, hmZd,
    hZc_sq_eq ▸ (hiC 2).const_mul _,
    hB_sq_eq ▸ (hiB 2).const_mul _,
    hB_4_eq ▸ (hiB 4).const_mul _,
    hZd_sq_eq ▸ (hiD 2).const_mul _, ?_, ?_, ?_, ?_⟩
  · rw [hZc_sq_eq, integral_const_mul, h2C, hTc_card, wCeNc_eq]
    push_cast; field_simp [hq]; ring
  · rw [hB_sq_eq, integral_const_mul, h2B, hTb_card]
    push_cast; field_simp [hq]
  · rw [hB_4_eq, integral_const_mul]
    calc (((q + 2 : ℝ) ^ 2)⁻¹ ^ 4) * ∫ ω, (∑ x ∈ Tb, wCeProd q ω x) ^ 4 ∂rademacherArrayMeasure
        ≤ (((q + 2 : ℝ) ^ 2)⁻¹ ^ 4) * (3 * (Tb.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h4B (by positivity)
      _ = 3 := by rw [hTb_card]; push_cast; field_simp [hq]
  · rw [hZd_sq_eq, integral_const_mul, h2D, hTd_card, wCeNd_eq]
    push_cast; field_simp [hq]; ring

end MomentHelpers

section TailBounds

private lemma wCe_zc_tail_ge (q : ℕ) :
    (3 / 8 : ℝ) ≤ rademacherArrayMeasure.real {ω | -2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0} := by
  let P : ℕ × ℕ × ℕ → Prop := fun idx ↦ idx.1 = 0 ∧ idx.2.1 = 0 ∧ idx.2.2 < wCeNc q
  let τ : RademacherArraySpace → RademacherArraySpace := fun ω idx ↦ if P idx then -ω idx else ω idx
  have hτ_mp := measurePreserving_negMask_rademacher P
  have hτ_neg : ∀ ω, wCeZc q (τ ω) = -wCeZc q ω := fun ω ↦ by
    rw [wCeZc_def, wCeZc_def, ← mul_neg]
    congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hP0 : P (0, 0, j.1) := ⟨rfl, rfl, j.2⟩
    have hP1 : ¬ P (0, 1, j.1) := by simp [P]
    simp [wCeProd_def, τ, hP0, hP1]
  have hmZc := (wCe_tail_moments q 0).1
  have hiZc := (wCe_tail_moments q 0).2.2.2.1
  have h2Zc := (wCe_tail_moments q 0).2.2.2.2.2.2.2.1
  have hle_eq : rademacherArrayMeasure {ω | wCeZc q ω ≤ 0} =
      rademacherArrayMeasure {ω | 0 ≤ wCeZc q ω} := by
    have hpre : τ ⁻¹' {ω | wCeZc q ω ≤ 0} = {ω | 0 ≤ wCeZc q ω} := by
      ext ω; simp [hτ_neg]
    rw [← hpre, hτ_mp.measure_preimage (measurableSet_le hmZc measurable_const).nullMeasurableSet]
  have hle_half : (1 / 2 : ℝ) ≤ rademacherArrayMeasure.real {ω | wCeZc q ω ≤ 0} := by
    have huniv : ({ω | wCeZc q ω ≤ 0} ∪ {ω | 0 ≤ wCeZc q ω}) = Set.univ := by
      ext ω; simp [le_total]
    have hsum : (1 : ℝ) ≤ rademacherArrayMeasure.real {ω | wCeZc q ω ≤ 0} +
        rademacherArrayMeasure.real {ω | 0 ≤ wCeZc q ω} := by
      calc (1 : ℝ) = rademacherArrayMeasure.real Set.univ := by simp
        _ = rademacherArrayMeasure.real ({ω | wCeZc q ω ≤ 0} ∪ {ω | 0 ≤ wCeZc q ω}) := by rw [huniv]
        _ ≤ _ := measureReal_union_le _ _
    have hreq : rademacherArrayMeasure.real {ω | wCeZc q ω ≤ 0} =
        rademacherArrayMeasure.real {ω | 0 ≤ wCeZc q ω} := by simp [Measure.real, hle_eq]
    linarith
  have hlt_eq : rademacherArrayMeasure {ω | wCeZc q ω < -2} =
      rademacherArrayMeasure {ω | 2 < wCeZc q ω} := by
    have hpre : τ ⁻¹' {ω | wCeZc q ω < -2} = {ω | 2 < wCeZc q ω} := by
      ext ω; simp [hτ_neg, neg_lt]
    rw [← hpre, hτ_mp.measure_preimage (measurableSet_lt hmZc measurable_const).nullMeasurableSet]
  have hlt_le : rademacherArrayMeasure.real {ω | wCeZc q ω < -2} ≤ 1 / 8 := by
    have hdisj : Disjoint {ω | wCeZc q ω < -2} {ω | 2 < wCeZc q ω} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        linarith [Set.mem_ofPred.mp h1, Set.mem_ofPred.mp h2]
    have hsub : {ω | wCeZc q ω < -2} ∪ {ω | 2 < wCeZc q ω} ⊆ {ω | (4 : ℝ) ≤ (wCeZc q ω) ^ 2} := by
      rintro ω (h1 | h2)
      · change 4 ≤ (wCeZc q ω) ^ 2; nlinarith [Set.mem_ofPred.mp h1]
      · change 4 ≤ (wCeZc q ω) ^ 2; nlinarith [Set.mem_ofPred.mp h2]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := rademacherArrayMeasure)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hiZc 4
    have h4 : rademacherArrayMeasure.real {ω | (4 : ℝ) ≤ (wCeZc q ω) ^ 2} ≤ 1 / 4 := by
      linarith
    have hunion := measureReal_union (μ := rademacherArrayMeasure) hdisj
      (measurableSet_lt measurable_const hmZc)
    have hmono := measureReal_mono (μ := rademacherArrayMeasure) hsub
    have hreq : rademacherArrayMeasure.real {ω | wCeZc q ω < -2} =
        rademacherArrayMeasure.real {ω | 2 < wCeZc q ω} := by simp [Measure.real, hlt_eq]
    linarith
  have hsplit : {ω | wCeZc q ω ≤ 0} ⊆ {ω | -2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0} ∪ {ω | wCeZc q ω < -2} :=
    fun ω hω ↦ by
      by_cases h : -2 ≤ wCeZc q ω
      · exact Or.inl ⟨h, hω⟩
      · exact Or.inr (lt_of_not_ge h)
  have hsub : rademacherArrayMeasure.real {ω | wCeZc q ω ≤ 0} ≤
      rademacherArrayMeasure.real {ω | -2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0} +
        rademacherArrayMeasure.real {ω | wCeZc q ω < -2} :=
    (measureReal_mono (μ := rademacherArrayMeasure) hsplit).trans (measureReal_union_le _ _)
  linarith

private lemma wCe_blk_tail_ge (q : ℕ) (r : Fin 16) :
    (1 / 96 : ℝ) ≤ rademacherArrayMeasure.real {ω | Real.sqrt (3 / 4 : ℝ) ≤ wCeBlk q r ω} := by
  let P : ℕ × ℕ × ℕ → Prop := fun idx ↦
    idx.1 = 0 ∧ idx.2.1 = 0 ∧
      wCeNc q + r.1 * (q + 2) ^ 4 ≤ idx.2.2 ∧ idx.2.2 < wCeNc q + (r.1 + 1) * (q + 2) ^ 4
  let τ : RademacherArraySpace → RademacherArraySpace := fun ω idx ↦ if P idx then -ω idx else ω idx
  have hτ_mp := measurePreserving_negMask_rademacher P
  have hτ_neg : ∀ ω, wCeBlk q r (τ ω) = -wCeBlk q r ω := fun ω ↦ by
    rw [wCeBlk_def, wCeBlk_def, ← mul_neg]
    congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := s.2
    have hP0 : P (0, 0, wCeNc q + (r.1 * (q + 2) ^ 4 + s.1)) := by
      dsimp only [P]
      refine ⟨rfl, rfl, by omega, ?_⟩
      rw [add_mul, one_mul]; omega
    have hP1 : ¬ P (0, 1, wCeNc q + (r.1 * (q + 2) ^ 4 + s.1)) := by simp [P]
    simp [wCeProd_def, τ, hP0, hP1]
  obtain ⟨_, hmB, _, _, hiB2, hiB4, _, _, h2B, h4B, _⟩ := wCe_tail_moments q r
  have hsq_ge :
      (1 / 48 : ℝ) ≤ rademacherArrayMeasure.real {ω | (3 / 4 : ℝ) ≤ (wCeBlk q r ω) ^ 2} := by
    let E : Set RademacherArraySpace := {ω | (3 / 4 : ℝ) ≤ (wCeBlk q r ω) ^ 2}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const (hmB.pow_const 2)
    have hpt : ∀ ω, (wCeBlk q r ω) ^ 2 ≤
        (6 * E.indicator (fun _ ↦ (1 : ℝ)) ω + (1 / 24 : ℝ) * (wCeBlk q r ω) ^ 4) + 3 / 4 :=
      fun ω ↦ by
        by_cases hω : ω ∈ E
        · rw [Set.indicator_of_mem hω]
          have h12 := sq_nonneg (12 - (wCeBlk q r ω) ^ 2)
          have h4 : (wCeBlk q r ω) ^ 4 = ((wCeBlk q r ω) ^ 2) ^ 2 := by ring
          linarith
        · rw [Set.indicator_of_notMem hω]
          have hlt : (wCeBlk q r ω) ^ 2 < 3 / 4 := lt_of_not_ge hω
          have h4nn : 0 ≤ (1 / 24 : ℝ) * (wCeBlk q r ω) ^ 4 := by positivity
          linarith
    have hi_ind : Integrable (E.indicator fun _ ↦ (1 : ℝ)) rademacherArrayMeasure :=
      (integrable_const 1).indicator hE_meas
    have hi1 : Integrable (fun ω ↦ 6 * E.indicator (fun _ ↦ (1 : ℝ)) ω) rademacherArrayMeasure :=
      hi_ind.const_mul 6
    have hi2 : Integrable (fun ω ↦ (1 / 24 : ℝ) * (wCeBlk q r ω) ^ 4) rademacherArrayMeasure :=
      hiB4.const_mul _
    have hi12 : Integrable (fun ω ↦
        6 * E.indicator (fun _ ↦ (1 : ℝ)) ω + (1 / 24 : ℝ) * (wCeBlk q r ω) ^ 4)
        rademacherArrayMeasure := hi1.add hi2
    have hint_rhs : Integrable (fun ω ↦
        (6 * E.indicator (fun _ ↦ (1 : ℝ)) ω + (1 / 24 : ℝ) * (wCeBlk q r ω) ^ 4) + 3 / 4)
        rademacherArrayMeasure := hi12.add (integrable_const _)
    have hint_le := integral_mono hiB2 hint_rhs hpt
    rw [integral_add hi12 (integrable_const _), integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_indicator hE_meas, setIntegral_const,
      smul_eq_mul, mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul, h2B] at hint_le
    linarith
  have hsym : rademacherArrayMeasure {ω | Real.sqrt (3 / 4 : ℝ) ≤ wCeBlk q r ω} =
      rademacherArrayMeasure {ω | wCeBlk q r ω ≤ -Real.sqrt (3 / 4 : ℝ)} := by
    have hpre : τ ⁻¹' {ω | Real.sqrt (3 / 4 : ℝ) ≤ wCeBlk q r ω} =
        {ω | wCeBlk q r ω ≤ -Real.sqrt (3 / 4 : ℝ)} := by
      ext ω; simp [hτ_neg, le_neg]
    rw [← hpre, hτ_mp.measure_preimage (measurableSet_le measurable_const hmB).nullMeasurableSet]
  have hsub : {ω | (3 / 4 : ℝ) ≤ (wCeBlk q r ω) ^ 2} ⊆
      {ω | Real.sqrt (3 / 4 : ℝ) ≤ wCeBlk q r ω} ∪ {ω | wCeBlk q r ω ≤ -Real.sqrt (3 / 4 : ℝ)} :=
    fun ω hω ↦ by
      have hsq : Real.sqrt (3 / 4 : ℝ) ^ 2 ≤ (wCeBlk q r ω) ^ 2 :=
        (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)).symm ▸ hω
      rcases le_or_gt 0 (wCeBlk q r ω) with hnn | hneg
      · left; exact (sq_le_sq₀ (Real.sqrt_nonneg _) hnn).mp hsq
      · right
        have h1 : Real.sqrt (3 / 4 : ℝ) ≤ -wCeBlk q r ω :=
          (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp (by simpa [neg_sq] using hsq)
        exact le_neg.mp h1
  have hreq : rademacherArrayMeasure.real {ω | Real.sqrt (3 / 4 : ℝ) ≤ wCeBlk q r ω} =
      rademacherArrayMeasure.real {ω | wCeBlk q r ω ≤ -Real.sqrt (3 / 4 : ℝ)} := by
    simp only [Measure.real, hsym]
  have hunion : rademacherArrayMeasure.real {ω | (3 / 4 : ℝ) ≤ (wCeBlk q r ω) ^ 2} ≤
      rademacherArrayMeasure.real {ω | Real.sqrt (3 / 4 : ℝ) ≤ wCeBlk q r ω} +
        rademacherArrayMeasure.real {ω | wCeBlk q r ω ≤ -Real.sqrt (3 / 4 : ℝ)} :=
    (measureReal_mono (μ := rademacherArrayMeasure) hsub).trans (measureReal_union_le _ _)
  linarith

/-- Joint tail lower bound for `(Z_c, Z_d)`:
`P(-2 ≤ Z_c ≤ 0 ∧ 2√3 ≤ Z_d) ≥ (3 / 8) * (1 / 96)^16` for every `q : ℕ`. -/
theorem wCe_joint_tail_ge (q : ℕ) :
    (3 / 8 : ℝ) * (1 / 96 : ℝ) ^ 16 ≤
      rademacherArrayMeasure.real
        {ω | (-2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0) ∧ 2 * Real.sqrt 3 ≤ wCeZd q ω} := by
  let S : Option (Fin 16) → Finset (ℕ × ℕ × ℕ) := fun
    | none => Finset.univ.biUnion fun j : Fin (wCeNc q) ↦ {(0, 0, j.1), (0, 1, j.1)}
    | some r => Finset.univ.biUnion fun s : Fin ((q + 2) ^ 4) ↦
        {(0, 0, wCeNc q + (r.1 * (q + 2) ^ 4 + s.1)),
          (0, 1, wCeNc q + (r.1 * (q + 2) ^ 4 + s.1))}
  have hS_disj : Pairwise fun a b ↦ Disjoint (S a) (S b) := fun a b hab ↦
    Finset.disjoint_left.mpr fun x hxa hxb ↦ by
      cases a with
      | none =>
        cases b with
        | none => exact hab rfl
        | some r =>
          simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hxa hxb
          rcases hxa with ⟨j, rfl | rfl⟩ <;> rcases hxb with ⟨s, h⟩ <;>
            rcases h with h | h <;>
            (have hc := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) h; have hj := j.2;
             dsimp at hc; omega)
      | some r₁ =>
        cases b with
        | none =>
          simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hxa hxb
          rcases hxa with ⟨s, rfl | rfl⟩ <;> rcases hxb with ⟨j, h⟩ <;>
            rcases h with h | h <;>
            (have hc := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) h; have hj := j.2;
             dsimp at hc; omega)
        | some r₂ =>
          have hrne : r₁.1 ≠ r₂.1 := fun hv ↦ hab (congrArg some (Fin.ext hv))
          simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hxa hxb
          rcases hxa with ⟨s₁, rfl | rfl⟩ <;> rcases hxb with ⟨s₂, h⟩ <;>
            rcases h with h | h <;>
            (have hc := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) h; dsimp at hc;
             have h1 : s₁.1 < (q + 2) ^ 4 := s₁.2;
             have h2 : s₂.1 < (q + 2) ^ 4 := s₂.2;
             rcases Nat.lt_or_gt_of_ne hrne with hlt | hlt
             · have hmul : (r₁.1 + 1) * (q + 2) ^ 4 ≤ r₂.1 * (q + 2) ^ 4 :=
                 Nat.mul_le_mul_right _ hlt
               rw [add_mul, one_mul] at hmul; omega
             · have hmul : (r₂.1 + 1) * (q + 2) ^ 4 ≤ r₁.1 * (q + 2) ^ 4 :=
                 Nat.mul_le_mul_right _ hlt
               rw [add_mul, one_mul] at hmul; omega)
  let F : Option (Fin 16) → RademacherArraySpace → ℝ := fun
    | none => wCeZc q
    | some r => wCeBlk q r
  let φ : ∀ a : Option (Fin 16), (S a → ℝ) → ℝ := fun
    | none => fun v ↦ (4 * (q + 2 : ℝ) ^ 2)⁻¹ * ∑ j : Fin (wCeNc q),
        v ⟨(0, 0, j.1), by simp [S]⟩ * v ⟨(0, 1, j.1), by simp [S]⟩
    | some r => fun v ↦ ((q + 2 : ℝ) ^ 2)⁻¹ * ∑ s : Fin ((q + 2) ^ 4),
        v ⟨(0, 0, wCeNc q + (r.1 * (q + 2) ^ 4 + s.1)), by simp [S]⟩ *
          v ⟨(0, 1, wCeNc q + (r.1 * (q + 2) ^ 4 + s.1)), by simp [S]⟩
  have hφ : ∀ a, Measurable (φ a) := fun
    | none => measurable_const.mul <|
        Finset.measurable_sum _ fun _ _ ↦ (measurable_pi_apply _).mul (measurable_pi_apply _)
    | some _ => measurable_const.mul <|
        Finset.measurable_sum _ fun _ _ ↦ (measurable_pi_apply _).mul (measurable_pi_apply _)
  have hindF : iIndepFun F rademacherArrayMeasure := by
    have hind := iIndepFun_finset_blocks hS_disj hφ
    have heq : (fun a ω ↦ φ a fun x : S a ↦ ω x.1) = F := by
      ext a ω
      cases a with
      | none => simp [φ, F, wCeZc_def, wCeProd_def]
      | some r => simp [φ, F, wCeBlk_def, wCeProd_def]
    exact heq ▸ hind
  let sets : Option (Fin 16) → Set ℝ := fun
    | none => {x | -2 ≤ x ∧ x ≤ 0}
    | some _ => {x | Real.sqrt (3 / 4 : ℝ) ≤ x}
  have hsets : ∀ a, MeasurableSet (sets a) := fun
    | none => (measurableSet_le measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const)
    | some _ => measurableSet_le measurable_const measurable_id
  have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindF)
    Finset.univ (sets := sets) fun a _ ↦ hsets a
  have hsub : (⋂ a ∈ (Finset.univ : Finset (Option (Fin 16))), F a ⁻¹' sets a) ⊆
      {ω | (-2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0) ∧ 2 * Real.sqrt 3 ≤ wCeZd q ω} := by
    intro ω hω
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage] at hω
    refine ⟨by simpa [F, sets] using hω none, ?_⟩
    rw [wCeZd_def]
    have hsum : (16 : ℝ) * Real.sqrt (3 / 4 : ℝ) ≤ ∑ r : Fin 16, wCeBlk q r ω := by
      calc (16 : ℝ) * Real.sqrt (3 / 4 : ℝ)
          = ∑ _r : Fin 16, Real.sqrt (3 / 4 : ℝ) := by simp
        _ ≤ ∑ r : Fin 16, wCeBlk q r ω := Finset.sum_le_sum fun r _ ↦ hω (some r)
    have hsqrt : (1 / 4 : ℝ) * ((16 : ℝ) * Real.sqrt (3 / 4 : ℝ)) = 2 * Real.sqrt 3 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    linarith
  have hmono := measureReal_mono (μ := rademacherArrayMeasure) hsub
  have hprod_real : rademacherArrayMeasure.real
      (⋂ a ∈ (Finset.univ : Finset (Option (Fin 16))), F a ⁻¹' sets a) =
      rademacherArrayMeasure.real {ω | -2 ≤ wCeZc q ω ∧ wCeZc q ω ≤ 0} *
        ∏ r : Fin 16, rademacherArrayMeasure.real
          {ω | Real.sqrt (3 / 4 : ℝ) ≤ wCeBlk q r ω} := by
    rw [Measure.real, hprod, Fintype.prod_option, ENNReal.toReal_mul, ENNReal.toReal_prod]
    simp [Measure.real, F, sets]
  rw [hprod_real] at hmono
  have hblk_prod : (1 / 96 : ℝ) ^ 16 ≤
      ∏ r : Fin 16, rademacherArrayMeasure.real {ω | Real.sqrt (3 / 4 : ℝ) ≤ wCeBlk q r ω} := by
    calc (1 / 96 : ℝ) ^ 16 = ∏ _r : Fin 16, (1 / 96 : ℝ) := by simp
      _ ≤ ∏ r : Fin 16, rademacherArrayMeasure.real {ω | Real.sqrt (3 / 4 : ℝ) ≤ wCeBlk q r ω} :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun r _ ↦ wCe_blk_tail_ge q r)
  exact (mul_le_mul (wCe_zc_tail_ge q) hblk_prod (by positivity) measureReal_nonneg).trans hmono

/-- Markov tail upper bound on `|wCeZd q ω|`: for `C > 0`, `P(|Z_d| > C) ≤ C⁻²`. -/
lemma wCe_zd_abs_gt_le (q : ℕ) {C : ℝ} (hC : 0 < C) :
    rademacherArrayMeasure.real {ω | C < |wCeZd q ω|} ≤ C⁻¹ ^ 2 := by
  have hiZd := (wCe_tail_moments q 0).2.2.2.2.2.2.1
  have h2Zd := (wCe_tail_moments q 0).2.2.2.2.2.2.2.2.2.2
  have hsub : {ω | C < |wCeZd q ω|} ⊆ {ω | C ^ 2 ≤ (wCeZd q ω) ^ 2} := fun ω hω ↦ by
    change C ^ 2 ≤ (wCeZd q ω) ^ 2
    rw [← sq_abs (wCeZd q ω)]
    exact (pow_lt_pow_left₀ (Set.mem_ofPred.mp hω) hC.le two_ne_zero).le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := rademacherArrayMeasure)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hiZd (C ^ 2)
  rw [h2Zd] at hmarkov
  refine (measureReal_mono (μ := rademacherArrayMeasure) hsub).trans ?_
  rw [inv_pow, ← one_div]
  exact (le_div_iff₀' (sq_pos_of_pos hC)).mpr hmarkov

end TailBounds

end Papers.arxiv_2310_01918
