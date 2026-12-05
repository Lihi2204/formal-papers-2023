module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00209.Defs
public import Papers.arxiv_2303_00209.FidelityAndTruncation
public import Papers.arxiv_2303_00209.Whitening
public import Papers.arxiv_2303_00209.TruncatedProgram
public import Papers.arxiv_2303_00209.TargetSystem
public import Papers.arxiv_2303_00209.BadnessLevels
public import Papers.arxiv_2303_00209.MainTheorem
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey

/-!
# Concrete Parity Extractor, Non-Vacuity Witnesses, and Lemma 5.3 Counterexample

This module provides:

1. The concrete Walsh–Hadamard (parity learning) sign matrix `walshHadamard N` on
   `Fin N → ZMod 2` and a proof via Parseval's identity (`Matrix.sum_neg_one_pow_val_dotProduct`
   from `CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey`) that it is a `(k', ℓ')`-`L_2`
   extractor with error `2^{-r'}` whenever `k' + 2 ℓ' + 2 r' ≤ N`.
2. An explicit pure-state preparation hybrid channel `preparePureHybridChannel`.
3. **Unconditional non-degenerate joint-hypothesis non-vacuity** (`thm_main_nonvacuous`) for
   `thm_main_explicit` and `thm_main` on `N = 2000`, `q = 1`, `m = 1`, `T = 1`.
4. **Public disproof of literal Lemma 5.3** (`lemma_ipbound_counterexample`, `main.tex:868-871`):
   under all standing hypotheses of Theorem 4.1 (`thm:main`) and `2^ℓ 2^{-n/2} ≤ ‖P‖₂ ≤ 4 · 2^ℓ
   2^{-n/2}`, there is a concrete `1`-step branching program with `q = 1, m = 1` where
   `⟨P^{τ^{(1)}}_{X|v,w}, P⟩ > ∑_β P^{τ^{(1)}}_{B|w}(β) · 2^β · 2^{-n} · (1 - 2^{-r})^{-3}`.
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder

section WalshHadamard

/-- Walsh–Hadamard (parity learning) sign matrix `M(a, x) = (-1)^{a · x}` on `𝔽₂^N`. -/
def walshHadamard (N : ℕ) : (Fin N → ZMod 2) → (Fin N → ZMod 2) → ℝ :=
  fun a x => (-1 : ℝ) ^ (a ⬝ᵥ x).val

theorem walshHadamard_isSignMatrix (N : ℕ) : IsSignMatrix (walshHadamard N) := by
  rw [isSignMatrix_iff]
  intro a x
  unfold walshHadamard
  rcases Nat.even_or_odd (a ⬝ᵥ x).val with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; rw [hk, ← two_mul, pow_mul]; norm_num
  · right; rw [hk, pow_succ, pow_mul]; norm_num

private theorem card_fin_zmod2_nat (N : ℕ) :
    Fintype.card (Fin N → ZMod 2) = 2 ^ N := by
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]

private theorem card_fin_zmod2 (N : ℕ) :
    (Fintype.card (Fin N → ZMod 2) : ℝ) = (2 : ℝ) ^ (N : ℝ) := by
  rw [card_fin_zmod2_nat, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]

private theorem neg_one_pow_zmod2_val (z : ZMod 2) :
    (-1 : ℝ) ^ z.val = if z = 0 then 1 else -1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  by_cases hz : z = 0
  · rw [hz, ZMod.val_zero, pow_zero]; simp
  · have hne0 : z.val ≠ 0 := fun h => hz ((ZMod.val_eq_zero z).mp h)
    have h1 : z.val = 1 := by omega
    rw [h1, pow_one, ite_eq_right_iff.mpr (fun h => absurd h hz)]

/-- Parseval identity for the Walsh–Hadamard matrix on `𝔽₂^N`:
`∑_a ⟨M_a, P⟩² = 2^N · ‖P‖₂²`. -/
theorem walshHadamard_parseval (N : ℕ) (P : (Fin N → ZMod 2) → ℝ) :
    ∑ a : Fin N → ZMod 2, (realInner (walshHadamard N a) P) ^ 2 =
      (2 : ℝ) ^ N * (vecL2Norm P) ^ 2 := by
  have hsq_term : ∀ a : Fin N → ZMod 2,
      (realInner (walshHadamard N a) P) ^ 2 =
        ∑ x : Fin N → ZMod 2, ∑ y : Fin N → ZMod 2,
          P x * P y * (-1 : ℝ) ^ (a ⬝ᵥ (x + y)).val := by
    intro a
    rw [sq, realInner_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [walshHadamard, dotProduct_add, ZMod.neg_one_pow_val_add]
    ring
  simp_rw [hsq_term]
  rw [Finset.sum_comm]
  have hswap : ∀ x : Fin N → ZMod 2,
      ∑ a : Fin N → ZMod 2, ∑ y : Fin N → ZMod 2, P x * P y * (-1 : ℝ) ^ (a ⬝ᵥ (x + y)).val =
        P x ^ 2 * (2 : ℝ) ^ N := by
    intro x
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin N → ZMod 2,
        ∑ a : Fin N → ZMod 2, P x * P y * (-1 : ℝ) ^ (a ⬝ᵥ (x + y)).val =
          if y = x then P x ^ 2 * (2 : ℝ) ^ N else 0 := by
      intro y
      rw [← Finset.mul_sum, Matrix.sum_neg_one_pow_val_dotProduct (x + y), Fintype.card_fin]
      have hiff : x + y = 0 ↔ y = x := by
        have h2 : ∀ u v : ZMod 2, u + v = 0 ↔ v = u := by decide
        constructor
        · intro h; funext i; exact (h2 _ _).mp (congrFun h i)
        · rintro rfl; funext i; exact (h2 _ _).mpr rfl
      by_cases hyx : y = x
      · subst hyx
        simp [hiff.mpr rfl, sq]
      · simp [mt hiff.mp hyx, hyx]
    simp_rw [hinner]
    simp
  simp_rw [hswap, ← Finset.sum_mul, vecL2Norm_sq]
  ring

/-- The Walsh–Hadamard matrix on `𝔽₂^N` is a `(k', ℓ')`-`L_2` extractor with error `2^{-r'}`
whenever `k' + 2 ℓ' + 2 r' ≤ N`. -/
theorem walshHadamard_isL2Extractor {N : ℕ} {k' ℓ' r' : ℝ}
    (hN : k' + 2 * ℓ' + 2 * r' ≤ (N : ℝ)) :
    IsL2Extractor (walshHadamard N) k' ℓ' r' := by
  classical
  refine ⟨walshHadamard_isSignMatrix N, fun P _ hP => ?_⟩
  have hcard : (Fintype.card (Fin N → ZMod 2) : ℝ) = (2 : ℝ) ^ (N : ℝ) := card_fin_zmod2 N
  have hlog : Real.logb 2 (Fintype.card (Fin N → ZMod 2)) = (N : ℝ) := by
    rw [hcard, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog] at hP
  let S := Finset.univ.filter fun a : Fin N → ZMod 2 =>
    (2 : ℝ) ^ (-r') ≤ |realInner (walshHadamard N a) P|
  have hmarkov : (S.card : ℝ) * ((2 : ℝ) ^ (-r')) ^ 2 ≤
      ∑ a : Fin N → ZMod 2, (realInner (walshHadamard N a) P) ^ 2 := by
    calc (S.card : ℝ) * ((2 : ℝ) ^ (-r')) ^ 2
        = ∑ _a ∈ S, ((2 : ℝ) ^ (-r')) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, (realInner (walshHadamard N a) P) ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have h1 : (2 : ℝ) ^ (-r') ≤ |realInner (walshHadamard N a) P| :=
            (Finset.mem_filter.mp ha).2
          rw [← sq_abs (realInner (walshHadamard N a) P)]
          exact pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ ∑ a : Fin N → ZMod 2, (realInner (walshHadamard N a) P) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hpars : ∑ a : Fin N → ZMod 2, (realInner (walshHadamard N a) P) ^ 2 ≤
      (2 : ℝ) ^ (2 * ℓ') := by
    rw [walshHadamard_parseval]
    have hl2_sq : (vecL2Norm P) ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ') * (2 : ℝ) ^ (-(N : ℝ)) := by
      have hsq : ((2 : ℝ) ^ ℓ' * (2 : ℝ) ^ (-(N : ℝ) / 2)) ^ 2 =
          (2 : ℝ) ^ (2 * ℓ') * (2 : ℝ) ^ (-(N : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1 <;> (congr 1; push_cast; ring)
      rw [← hsq]
      exact pow_le_pow_left₀ (vecL2Norm_nonneg P) hP 2
    calc (2 : ℝ) ^ N * (vecL2Norm P) ^ 2
        ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ (2 * ℓ') * (2 : ℝ) ^ (-(N : ℝ))) :=
          mul_le_mul_of_nonneg_left hl2_sq (by positivity)
      _ = (2 : ℝ) ^ (2 * ℓ') * ((2 : ℝ) ^ (N : ℝ) * (2 : ℝ) ^ (-(N : ℝ))) := by
          rw [Real.rpow_natCast]; ring
      _ = (2 : ℝ) ^ (2 * ℓ') := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, mul_one]
  have h2r_sq : ((2 : ℝ) ^ (-r')) ^ 2 = (2 : ℝ) ^ (-2 * r') := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hcard_le : (S.card : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ' + 2 * r') := by
    have h1 : (S.card : ℝ) * (2 : ℝ) ^ (-2 * r') ≤ (2 : ℝ) ^ (2 * ℓ') := by
      rw [← h2r_sq]; exact hmarkov.trans hpars
    calc (S.card : ℝ)
        = (S.card : ℝ) * (2 : ℝ) ^ (-2 * r') * (2 : ℝ) ^ (2 * r') := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show -2 * r' + 2 * r' = 0 by ring, Real.rpow_zero, mul_one]
      _ ≤ (2 : ℝ) ^ (2 * ℓ') * (2 : ℝ) ^ (2 * r') :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ (2 * ℓ' + 2 * r') := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
  rw [hcard]
  calc (S.card : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ' + 2 * r') := hcard_le
    _ ≤ (2 : ℝ) ^ (-k' + (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2 : ℝ) ^ (-k') * (2 : ℝ) ^ (N : ℝ) := Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _

end WalshHadamard

section PurePreparationChannel

/-- Hybrid channel preparing the pure computational basis state `|v0, w0⟩⟨v0, w0|`:
`ρ ↦ Tr[ρ] · |v0, w0⟩⟨v0, w0|`. -/
noncomputable def preparePureHybridChannel {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (v0 : V) (w0 : W) : HybridChannel V W where
  toLinearMap :=
    { toFun := fun A => A.trace • Matrix.single (v0, w0) (v0, w0) (1 : ℂ)
      map_add' := fun A B => by rw [trace_add, add_smul]
      map_smul' := fun c A => by simp [trace_smul] }
  exists_kraus := by
    let e := (Fintype.equivFin (V × W)).symm
    let K : Fin (Fintype.card (V × W)) → Matrix (V × W) (V × W) ℂ :=
      fun j => Matrix.single (v0, w0) (e j) (1 : ℂ)
    refine ⟨Fintype.card (V × W), K, ?_, ?_⟩
    · apply Matrix.ext; intro p q
      rw [Matrix.sum_apply, Matrix.one_apply]
      have hterm : ∀ j : Fin (Fintype.card (V × W)),
          ((K j)ᴴ * K j) p q = if p = e j ∧ q = e j then 1 else 0 := by
        intro j
        rw [Matrix.mul_apply, Finset.sum_eq_single (v0, w0)]
        · simp only [K, conjTranspose_apply, Matrix.single_apply, true_and]
          by_cases hp : e j = p
          · subst hp
            by_cases hq : e j = q
            · subst hq; simp
            · simp [hq, Ne.symm hq]
          · simp [hp, Ne.symm hp]
        · intro r _ hr
          simp [K, conjTranspose_apply, Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      by_cases hpq : p = q
      · subst hpq
        rw [Finset.sum_eq_single (e.symm p)]
        · simp
        · intro j _ hj
          have hne : p ≠ e j := fun h => hj (by rw [h, Equiv.symm_apply_apply])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hpq, ite_false]
        exact Finset.sum_eq_zero fun j _ => by
          have : ¬ (p = e j ∧ q = e j) := fun ⟨h1, h2⟩ => hpq (h1.trans h2.symm)
          simp [this]
    · intro A
      apply Matrix.ext; intro p q
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.single_apply,
        Matrix.sum_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hterm : ∀ j : Fin (Fintype.card (V × W)),
          (K j * A * (K j)ᴴ) p q =
            if (v0, w0) = p ∧ (v0, w0) = q then A (e j) (e j) else 0 := by
        intro j
        rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
        · rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
          · simp only [K, conjTranspose_apply, Matrix.single_apply, and_true]
            by_cases hp : (v0, w0) = p
            · by_cases hq : (v0, w0) = q
              · subst hp; subst hq; simp
              · subst hp; simp [hq]
            · simp [hp]
          · intro r _ hr; simp [K, Ne.symm hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr; simp [K, conjTranspose_apply, Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      by_cases h : (v0, w0) = p ∧ (v0, w0) = q
      · rcases h with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        rw [Matrix.trace]
        exact (Fintype.sum_equiv e (fun j => A (e j) (e j)) (fun r => A r r) (fun _ => rfl)).symm
      · simp [h]
  preserves_classical := fun ρ _ => IsClassicalOnSnd.of_forall fun v1 v2 w1 w2 hne => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.single_apply,
      Prod.mk.injEq, smul_eq_mul]
    have hnot : ¬ ((v0 = v1 ∧ w0 = w1) ∧ (v0 = v2 ∧ w0 = w2)) :=
      fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => hne (h1.symm.trans h2)
    simp [hnot]

theorem preparePureHybridChannel_apply {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (v0 : V) (w0 : W) (A : Matrix (V × W) (V × W) ℂ) :
    (preparePureHybridChannel v0 w0).toQuantumChannel A =
      A.trace • Matrix.single (v0, w0) (v0, w0) (1 : ℂ) := by rfl

end PurePreparationChannel

section NonVacuityAndCounterexample

private theorem thm_main_nonvacuous_of_eq (N : ℕ) (hN : N = 2000) :
    let X := Fin N → ZMod 2
    let M := walshHadamard N
    ∃ (bp : HybridBranchingProgram X X 1 1 1),
      IsSignMatrix M ∧
      IsL2Extractor M 20 700 200 ∧
      (15 : ℝ) ≤ 20 ∧ (660 : ℝ) ≤ 700 ∧ (28 : ℝ) ≤ 200 ∧
      (700 : ℝ) ≤ Real.logb 2 (Fintype.card X) ∧
      ((1 : ℕ) : ℝ) ≤ (20 - 1) * 700 / 44 ∧
      ((1 : ℕ) : ℝ) ≤ paramR 20 700 200 - 7 ∧
      ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (paramR 20 700 200 - 2) ∧
      bp.successProb M ≤ 20 * (2 : ℝ) ^ (((1 : ℕ) : ℝ) - paramR 20 700 200) := by
  let X := Fin N → ZMod 2
  let M := walshHadamard N
  let v0 : QubitBasis 1 := fun _ => false
  let w0 : BitSpace 1 := fun _ => false
  let bp : HybridBranchingProgram X X 1 1 1 :=
    { step := fun _ _ _ => preparePureHybridChannel v0 w0
      decode := fun _ _ _ => 0 }
  have hN_r : (N : ℝ) = 2000 := by exact_mod_cast hN
  have hSign : IsSignMatrix M := walshHadamard_isSignMatrix N
  have hExt : IsL2Extractor M 20 700 200 := walshHadamard_isL2Extractor (by rw [hN_r]; norm_num)
  have hlog : Real.logb 2 (Fintype.card X) = 2000 := by
    rw [card_fin_zmod2 N, Real.logb_rpow (by norm_num) (by norm_num), hN_r]
  have hr_eq : paramR 20 700 200 = 19 / 2 := by
    rw [paramR_eq]
    norm_num [min_def]
  have hℓn : (700 : ℝ) ≤ Real.logb 2 (Fintype.card X) := by rw [hlog]; norm_num
  have hm : ((1 : ℕ) : ℝ) ≤ (20 - 1) * 700 / 44 := by norm_num
  have hq : ((1 : ℕ) : ℝ) ≤ paramR 20 700 200 - 7 := by rw [hr_eq]; norm_num
  have hT : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (paramR 20 700 200 - 2) := by
    rw [hr_eq]
    calc ((1 : ℕ) : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((19 / 2 : ℝ) - 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact ⟨bp, hSign, hExt, by norm_num, by norm_num, by norm_num, hℓn, hm, hq, hT,
    thm_main_explicit bp hSign hExt (by norm_num) (by norm_num) (by norm_num) hℓn hm hq hT⟩

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Theorem 4.1
(`thm_main_explicit` and `thm_main`): on `X = A = 𝔽₂^2000`, `M = walshHadamard 2000`,
`k' = 20`, `ℓ' = 700`, `r' = 200`, `q = 1`, `m = 1`, `T = 1`, every hypothesis of
`thm_main_explicit` holds simultaneously and `bp.successProb M ≤ 20 * 2^{1 - 9.5}`. -/
theorem thm_main_nonvacuous :
    let X := Fin 2000 → ZMod 2
    let M := walshHadamard 2000
    ∃ (bp : HybridBranchingProgram X X 1 1 1),
      IsSignMatrix M ∧
      IsL2Extractor M 20 700 200 ∧
      (15 : ℝ) ≤ 20 ∧ (660 : ℝ) ≤ 700 ∧ (28 : ℝ) ≤ 200 ∧
      (700 : ℝ) ≤ Real.logb 2 (Fintype.card X) ∧
      ((1 : ℕ) : ℝ) ≤ (20 - 1) * 700 / 44 ∧
      ((1 : ℕ) : ℝ) ≤ paramR 20 700 200 - 7 ∧
      ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (paramR 20 700 200 - 2) ∧
      bp.successProb M ≤ 20 * (2 : ℝ) ^ (((1 : ℕ) : ℝ) - paramR 20 700 200) :=
  thm_main_nonvacuous_of_eq 2000 rfl

/-- Helper equivalence identifying vectors in `𝔽₂^N` whose first `K` coordinates vanish with
`𝔽₂^(N - K)`. -/
private def zeroPrefixEquiv (N K : ℕ) (hK : K ≤ N) :
    {x : Fin N → ZMod 2 // ∀ i : Fin K, x ⟨i.val, by omega⟩ = 0} ≃ (Fin (N - K) → ZMod 2) where
  toFun x j := x.1 ⟨K + j.val, by omega⟩
  invFun y := ⟨fun i => if h : i.val < K then 0 else y ⟨i.val - K, by omega⟩,
    fun i => by simp only [i.isLt, ↓reduceDIte]⟩
  left_inv x := by
    ext i
    by_cases h : i.val < K
    · simp only [h, ↓reduceDIte]
      exact (x.2 ⟨i.val, h⟩).symm
    · simp only [h, ↓reduceDIte]
      exact congrArg x.1 (Fin.ext (by dsimp only; omega))
  right_inv y := by
    ext j
    have hnot : ¬ K + j.val < K := by omega
    simp only [hnot, ↓reduceDIte]
    exact congrArg y (Fin.ext (by dsimp only; omega))

/-- Helper equivalence identifying vectors in `𝔽₂^N` whose last `N - K` coordinates vanish with
`𝔽₂^K`. -/
private def zeroSuffixEquiv (N K : ℕ) (hK : K ≤ N) :
    {a : Fin N → ZMod 2 // ∀ j : Fin (N - K), a ⟨K + j.val, by omega⟩ = 0} ≃
      (Fin K → ZMod 2) where
  toFun a i := a.1 ⟨i.val, by omega⟩
  invFun y := ⟨fun i => if h : i.val < K then y ⟨i.val, h⟩ else 0,
    fun j => by
      have hnot : ¬ K + j.val < K := by omega
      simp only [hnot, ↓reduceDIte]⟩
  left_inv a := by
    ext i
    by_cases h : i.val < K
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact (a.2 ⟨i.val - K, by omega⟩).symm.trans (congrArg a.1 (Fin.ext (by dsimp only; omega)))
  right_inv y := by
    ext i
    simp only [i.isLt, ↓reduceDIte]

/-- Helper equivalence identifying vectors in `𝔽₂^N` with `x 0 = 0` with `𝔽₂^(N - 1)`. -/
private def zeroCoord0Equiv (N : ℕ) (hN : 1 ≤ N) :
    {x : Fin N → ZMod 2 // x ⟨0, hN⟩ = 0} ≃ (Fin (N - 1) → ZMod 2) where
  toFun x j := x.1 ⟨1 + j.val, by omega⟩
  invFun y := ⟨fun i => if h : i.val = 0 then 0 else y ⟨i.val - 1, by omega⟩,
    by simp only [↓reduceDIte]⟩
  left_inv x := by
    ext i
    by_cases h : i.val = 0
    · simp only [h, ↓reduceDIte]
      have hi : i = ⟨0, hN⟩ := Fin.ext h
      rw [hi]; exact x.2.symm
    · simp only [h, ↓reduceDIte]
      exact congrArg x.1 (Fin.ext (by dsimp only; omega))
  right_inv y := by
    ext j
    have hne : 1 + j.val ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    exact congrArg y (Fin.ext (by dsimp only; omega))

private noncomputable def counterexampleBP (N : ℕ) (hN : 1 ≤ N) :
    HybridBranchingProgram (Fin N → ZMod 2) (Fin N → ZMod 2) 1 1 1 where
  step := fun _ a b =>
    if a = Pi.single (⟨0, hN⟩ : Fin N) (1 : ZMod 2) ∧ b = true then
      preparePureHybridChannel (fun _ => false) (fun _ => false)
    else
      preparePureHybridChannel (fun _ => true) (fun _ => false)
  decode := fun _ _ _ => 0

private theorem lemma_ipbound_counterexample_of_eq (N K : ℕ) (hN : N = 2000) (hK : K = 230) :
    let X := Fin N → ZMod 2
    let M := walshHadamard N
    let r := paramR 20 700 200
    let ℓ := paramL 20 700 200
    let n := Real.logb 2 (Fintype.card X)
    ∃ (bp : HybridBranchingProgram X X 1 1 1) (P : X → ℝ)
      (v : EuclideanSpace ℂ (QubitBasis 1)) (w : BitSpace 1),
      IsSignMatrix M ∧
      IsL2Extractor M 20 700 200 ∧
      (15 : ℝ) ≤ 20 ∧ (660 : ℝ) ≤ 700 ∧ (28 : ℝ) ≤ 200 ∧
      (700 : ℝ) ≤ n ∧
      ((1 : ℕ) : ℝ) ≤ (20 - 1) * 700 / 44 ∧
      ((1 : ℕ) : ℝ) ≤ r - 7 ∧
      ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r - 2) ∧
      IsDistribution P ∧
      (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2) ≤ vecL2Norm P ∧
      vecL2Norm P ≤ 4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2) ∧
      ‖v‖ = 1 ∧
      0 < (condXOfVec (truncTau bp M ℓ r 1 le_rfl) v w).trace.re ∧
      (∑ β : Fin 2, badnessDistW (tauWithBadnessBlock bp M ℓ r P 1 le_rfl) w β *
        (2 : ℝ) ^ β.val * (2 : ℝ) ^ (-n) * (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ)))) <
        realInner (inducedDist (truncTau bp M ℓ r 1 le_rfl) v w) P := by
  classical
  have hKN : K ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hK1 : 1 ≤ K := by omega
  have hN_r : (N : ℝ) = 2000 := by exact_mod_cast hN
  have hK_r : (K : ℝ) = 230 := by exact_mod_cast hK
  have hNK_r : ((N - K : ℕ) : ℝ) = 1770 := by rw [Nat.cast_sub hKN, hN_r, hK_r]; norm_num
  let X := Fin N → ZMod 2
  let M := walshHadamard N
  set r : ℝ := paramR 20 700 200
  set ℓ : ℝ := paramL 20 700 200
  set n : ℝ := Real.logb 2 (Fintype.card X)
  have hr_eq : r = 19 / 2 := by dsimp only [r]; rw [paramR_eq]; norm_num [min_def]
  have hℓ_eq : ℓ = 1149 / 10 := by
    dsimp only [ℓ]; rw [paramL_eq, show paramR 20 700 200 = 19 / 2 from hr_eq]; norm_num
  have hcardX : (Fintype.card X : ℝ) = (2 : ℝ) ^ (N : ℝ) := card_fin_zmod2 N
  have hcardX_nat : (Fintype.card X : ℝ) = (2 : ℝ) ^ N := by
    rw [card_fin_zmod2_nat N, Nat.cast_pow, Nat.cast_ofNat]
  have hn_eq : n = 2000 := by
    simp only [n]; rw [hcardX, Real.logb_rpow (by norm_num) (by norm_num), hN_r]
  have h2n : (2 : ℝ) ^ (-n) = (Fintype.card X : ℝ)⁻¹ := two_rpow_neg_logb_card (X := X)
  -- Target subset `S = {x | ∀ i < K, x i = 0}` and uniform distribution `P` on `S`.
  let S : Finset X := Finset.univ.filter fun x => ∀ i : Fin K, x ⟨i.val, by omega⟩ = 0
  have hS_card : S.card = 2 ^ (N - K) := by
    have h1 : S.card = Fintype.card {x : X // ∀ i : Fin K, x ⟨i.val, by omega⟩ = 0} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr (zeroPrefixEquiv N K hKN), card_fin_zmod2_nat]
  let P : X → ℝ := fun x => if x ∈ S then ((2 : ℝ) ^ (N - K))⁻¹ else 0
  have hP_dist : IsDistribution P := by
    refine ⟨fun x => by simp only [P]; split_ifs <;> positivity, ?_⟩
    simp only [P, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS_card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have hP_l2_val : vecL2Norm P = (2 : ℝ) ^ (115 : ℝ) * (2 : ℝ) ^ (-n / 2) := by
    have hsq : (vecL2Norm P) ^ 2 = ((2 : ℝ) ^ (115 : ℝ) * (2 : ℝ) ^ (-n / 2)) ^ 2 := by
      rw [vecL2Norm_sq]
      have hL : ∑ x : X, P x ^ 2 = ((2 : ℝ) ^ (N - K))⁻¹ := by
        have hterm : ∀ x : X, P x ^ 2 = if x ∈ S then (((2 : ℝ) ^ (N - K))⁻¹) ^ 2 else 0 :=
          fun x => by simp only [P]; split_ifs <;> simp
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS_card,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, sq]
        have hne : (2 : ℝ) ^ (N - K) ≠ 0 := by positivity
        field_simp [hne]
      rw [hL, hn_eq, mul_pow,
        ← Real.rpow_natCast (2 : ℝ) (N - K), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (115 : ℝ)) 2,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(2000 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; rw [hNK_r]; push_cast; norm_num
    rw [← Real.sqrt_sq (vecL2Norm_nonneg P), hsq, Real.sqrt_sq (by positivity)]
  have hP_l2_lo : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2) ≤ vecL2Norm P := by
    rw [hP_l2_val, hℓ_eq]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
  have hP_l2_hi : vecL2Norm P ≤ 4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2) := by
    rw [hP_l2_val, hℓ_eq]
    have h4 : 4 * (2 : ℝ) ^ (1149 / 10 : ℝ) = (2 : ℝ) ^ (1169 / 10 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; norm_num
    rw [h4]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
  -- Concrete 1-step hybrid branching program `bp` routing `(aStar, true)` to `|v0, w0⟩`
  -- and every other `(a, b)` to `|v1, w0⟩`.
  let i0 : Fin N := ⟨0, hN1⟩
  let aStar : X := Pi.single i0 1
  let v0 : QubitBasis 1 := fun _ => false
  let v1 : QubitBasis 1 := fun _ => true
  let w0 : BitSpace 1 := fun _ => false
  have hv01 : v0 ≠ v1 := fun h => by
    have := congrFun h ⟨0, by omega⟩
    simp [v0, v1] at this
  let bp : HybridBranchingProgram X X 1 1 1 := counterexampleBP N hN1
  have hbp_step : ∀ a b, bp.step ⟨0, by omega⟩ a b =
      if a = aStar ∧ b = true then preparePureHybridChannel v0 w0
      else preparePureHybridChannel v1 w0 := fun _ _ => rfl
  let ev0 : EuclideanSpace ℂ (QubitBasis 1) := EuclideanSpace.single v0 1
  have hev0_norm : ‖ev0‖ = 1 := by simp [ev0]
  -- At stage `t = 0`, `truncTau 0 = initialState`, so `truncTauStar/Circ/Inf = initialState`.
  have hinit_dist : ∀ (v : EuclideanSpace ℂ (QubitBasis 1)) (w : BitSpace 1),
      0 < (condXOfVec (initialState X 1 1) v w).trace.re →
      inducedDist (initialState X 1 1) v w = fun _ => (Fintype.card X : ℝ)⁻¹ := by
    intro v w hpos
    have hdiag : ∀ x : X, (condXOfVec (initialState X 1 1) v w x x).re =
        (Fintype.card X : ℝ)⁻¹ * (condXOfVec (initialState X 1 1) v w).trace.re := by
      have hconst : ∀ x y : X,
          (condXOfVec (initialState X 1 1) v w x x).re =
            (condXOfVec (initialState X 1 1) v w y y).re := by
        intro x y
        congr 1
        simp only [condXOfVec_apply, initialState_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j <;> simp [hij]
      intro x
      have htr : (condXOfVec (initialState X 1 1) v w).trace.re =
          (Fintype.card X : ℝ) * (condXOfVec (initialState X 1 1) v w x x).re := by
        simp only [Matrix.trace, diag_apply, Complex.re_sum]
        rw [Finset.sum_congr rfl fun y _ => hconst y x, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      rw [htr, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul]
    funext x
    rw [inducedDist_apply, hdiag x, mul_div_cancel_right₀ _ hpos.ne']
  have htr_unif_untrunc : ∀ (P0 : EuclideanSpace ℂ (QubitBasis 1) → BitSpace 1 → Prop),
      (∀ v w, ‖v‖ = 1 → 0 < (condXOfVec (initialState X 1 1) v w).trace.re → P0 v w) →
      truncateCQ (initialState X 1 1) P0 = initialState X 1 1 := by
    intro P0 hP0
    have hnil : ∀ w, (chosenTruncationWitness (condXV (initialState X 1 1) w)
        (fun v => P0 v w)).vecs = [] := by
      intro w
      cases h : (chosenTruncationWitness (condXV (initialState X 1 1) w)
          (fun v => P0 v w)).vecs with
      | nil => rfl
      | cons u rest =>
        exfalso
        let wt := chosenTruncationWitness (condXV (initialState X 1 1) w) (fun v => P0 v w)
        let j0 : Fin wt.vecs.length := ⟨0, by simp [wt, h]⟩
        have hv0 := wt.violated j0
        have hn0 : ‖wt.vecs[j0]‖ = 1 := (wt.orthonormal j0).1
        exact hv0.2 (hP0 wt.vecs[j0] w hn0 (by rw [condXOfVec_eq_condXOfVecBip]; exact hv0.1))
    apply Matrix.ext
    rintro ⟨x, i, w⟩ ⟨x', j, w'⟩
    by_cases hw : w = w'
    · subst hw
      have h1 := congrFun (congrFun (condXV_truncateCQ (initialState X 1 1) P0 w) (x, i)) (x', j)
      have hproj : (chosenTruncationWitness (condXV (initialState X 1 1) w)
          (fun v => P0 v w)).projV = 1 := by
        rw [TruncationWitness.projV_eq, hnil w, orthCompProj_nil]
      rw [condXV_apply, truncateBipOfWitness_eq, hproj, one_kronecker_one, Matrix.one_mul,
        Matrix.mul_one, condXV_apply] at h1
      exact h1
    · rw [(truncateCQ_isCQSystem (initialState_isCQSystem X 1 1) P0).classicalXW.apply_eq_zero
        (Or.inr hw), (initialState_isCQSystem X 1 1).classicalXW.apply_eq_zero (Or.inr hw)]
  have hτ0_star : truncTauStar bp M ℓ r 0 (Nat.zero_le 1) = initialState X 1 1 := by
    rw [truncTauStar_eq, tauStarOf_eq, truncTau_zero]
    refine htr_unif_untrunc _ fun v w _ hpos => ?_
    rw [propG2_iff, hinit_dist v w hpos]
    have hsq : (vecL2Norm (fun _ : X => (Fintype.card X : ℝ)⁻¹)) ^ 2 =
        ((2 : ℝ) ^ (-n / 2)) ^ 2 := by
      rw [vecL2Norm_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        two_rpow_neg_half_logb_card_sq (X := X), sq]
      have hne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      field_simp [hne]
    have hl2 : vecL2Norm (fun _ : X => (Fintype.card X : ℝ)⁻¹) = (2 : ℝ) ^ (-n / 2) := by
      rw [← Real.sqrt_sq (vecL2Norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
    rw [hl2]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      rw [hℓ_eq]
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
        _ ≤ (2 : ℝ) ^ (1149 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (2 : ℝ) ^ (-n / 2) = 1 * (2 : ℝ) ^ (-n / 2) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hτ0_circ : truncTauCirc bp M ℓ r 0 (Nat.zero_le 1) = initialState X 1 1 := by
    rw [truncTauCirc_eq, hτ0_star]
    apply Matrix.ext; rintro ⟨x, i, w⟩ ⟨x', j, w'⟩
    by_cases hxw : x = x' ∧ w = w'
    · rcases hxw with ⟨rfl, rfl⟩
      have hc := congrFun (congrFun (tauCircOf_condV (initialState X 1 1) ℓ r x w) i) j
      simp only [condV_apply] at hc
      rw [hc]
      have hind : indicatorG (initialState X 1 1) ℓ r x w := by
        rw [indicatorG_iff]
        have htr : (condXOfW (initialState X 1 1) w).trace.re = (2 : ℝ)⁻¹ := by
          simp only [Matrix.trace, diag_apply, condXOfW_apply, initialState_apply, ite_true,
            mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcardV : Fintype.card (QubitBasis 1) = 2 := by rw [card_qubitBasis]; norm_num
          rw [hcardV]
          have hne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
          have hval : ((Fintype.card X : ℂ) * ((2 : ℂ) *
              ((Fintype.card X : ℂ)⁻¹ * ((2 : ℂ) ^ 1)⁻¹ * ((2 : ℂ) ^ 1)⁻¹))) = (2 : ℂ)⁻¹ := by
            field_simp [hne]
          have hre := congrArg Complex.re hval
          simpa using hre
        refine ⟨by rw [htr]; norm_num, ?_⟩
        have hdiag : (condXOfW (initialState X 1 1) w x x).re =
            (Fintype.card X : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
          simp only [condXOfW_apply, initialState_apply, ite_true, mul_one,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcardV : Fintype.card (QubitBasis 1) = 2 := by rw [card_qubitBasis]; norm_num
          rw [hcardV]
          have hval : (2 : ℂ) * ((Fintype.card X : ℂ)⁻¹ * ((2 : ℂ) ^ 1)⁻¹ * ((2 : ℂ) ^ 1)⁻¹) =
              (Fintype.card X : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by ring
          have hre := congrArg Complex.re hval
          simpa using hre
        rw [inducedDistW_apply, hdiag, htr, mul_div_cancel_right₀ _ (by norm_num), ← h2n]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ + 5 * r) := by
          rw [hℓ_eq, hr_eq]
          calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
            _ ≤ (2 : ℝ) ^ (2 * (1149 / 10 : ℝ) + 5 * (19 / 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        calc (2 : ℝ) ^ (-n) = 1 * (2 : ℝ) ^ (-n) := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ (2 * ℓ + 5 * r) * (2 : ℝ) ^ (-n) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
      simp only [hind, ↓reduceIte, condV_apply]
    · have hne : x ≠ x' ∨ w ≠ w' := not_and_or.mp hxw
      rw [(tauCircOf_isCQSystem (initialState_isCQSystem X 1 1) ℓ r).classicalXW.apply_eq_zero hne,
        (initialState_isCQSystem X 1 1).classicalXW.apply_eq_zero hne]
  have hτ0_inf : truncTauInf bp M ℓ r 0 (Nat.zero_le 1) = initialState X 1 1 := by
    rw [truncTauInf_eq, tauInfOf_eq, hτ0_star, hτ0_circ]
    refine htr_unif_untrunc _ fun v w _ hpos => ?_
    refine ⟨?_, ?_⟩
    · rw [propGInf_iff, hinit_dist v w hpos]
      have hlinf : lInfNorm (fun _ : X => (Fintype.card X : ℝ)⁻¹) ≤ (2 : ℝ) ^ (-n) := by
        rw [h2n]
        exact (lInfNorm_le_iff (inv_nonneg.mpr (Nat.cast_nonneg _))).mpr fun x => by
          rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ + 9 * r) := by
        rw [hℓ_eq, hr_eq]
        calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
          _ ≤ (2 : ℝ) ^ (2 * (1149 / 10 : ℝ) + 9 * (19 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact hlinf.trans (by
        calc (2 : ℝ) ^ (-n) = 1 * (2 : ℝ) ^ (-n) := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-n) :=
            mul_le_mul_of_nonneg_right h1 (by positivity))
    · rw [propGt_iff]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-r) * (condXOfVec (initialState X 1 1) v w).trace.re :=
        mul_nonneg (by positivity) hpos.le
      linarith
  have hτ0_a : ∀ a : X, a ≠ 0 → truncTauA bp M ℓ r 0 (Nat.zero_le 1) a = initialState X 1 1 := by
    intro a ha0
    rw [truncTauA_eq, tauAOf_eq, hτ0_inf]
    refine htr_unif_untrunc _ fun v w _ hpos => ?_
    rw [propGa_iff, hinit_dist v w hpos, realInner_eq_sum]
    have hsum0 : ∑ x : X, M a x * (Fintype.card X : ℝ)⁻¹ = 0 := by
      rw [← Finset.sum_mul]
      have h1 : ∑ x : X, M a x = 0 := by
        have hdot := Matrix.sum_neg_one_pow_val_dotProduct a
        have heq : ∑ x : X, M a x = ∑ x : X, (-1 : ℝ) ^ (x ⬝ᵥ a).val :=
          Finset.sum_congr rfl fun x _ => by simp only [M, walshHadamard, dotProduct_comm]
        rw [heq, hdot, ite_eq_right_iff.mpr (fun h => absurd h ha0)]
      rw [h1, zero_mul]
    rw [hsum0, abs_zero]; positivity
  -- Compute LHS: `realInner (inducedDist (truncTau 1) ev0 w0) P = 2 * 2^{-n}`.
  have haStar_ne : aStar ≠ 0 := by
    intro h
    have h0 := congrFun h i0
    simp only [aStar, Pi.single_eq_same] at h0
    exact one_ne_zero h0
  have hM_aStar : ∀ x : X, M aStar x = if x i0 = 0 then 1 else -1 := by
    intro x
    have hdot : aStar ⬝ᵥ x = x i0 := by
      rw [dotProduct, Finset.sum_eq_single i0]
      · simp only [aStar, Pi.single_eq_same, one_mul]
      · intro i _ hi
        simp only [aStar, Pi.single_eq_of_ne hi, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [M, walshHadamard, hdot]
    exact neg_one_pow_zmod2_val _
  have hcond1_diag : ∀ x : X,
      condXOfVec (truncTau bp M ℓ r 1 le_rfl) ev0 w0 x x =
        if x i0 = 0 then
          ((Fintype.card X : ℂ)⁻¹ * (Fintype.card X : ℂ)⁻¹)
        else 0 := by
    intro x
    have hdiag_ev0 : condXOfVec (truncTau bp M ℓ r 1 le_rfl) ev0 w0 x x =
        truncTau bp M ℓ r 1 le_rfl (x, v0, w0) (x, v0, w0) := by
      rw [condXOfVec_apply, Finset.sum_eq_single v0]
      · rw [Finset.sum_eq_single v0]
        · simp [ev0, EuclideanSpace.single]
        · intro j _ hj; simp [ev0, EuclideanSpace.single, hj]
        · intro h; exact absurd (Finset.mem_univ v0) h
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ => by simp [ev0, EuclideanSpace.single, hi]
      · intro h; exact absurd (Finset.mem_univ v0) h
    rw [hdiag_ev0, truncTau_succ, evolveStepFamily_apply]
    have hterm : ∀ a : X,
        cqOfVWBlocks (fun y => (bp.step ⟨0, by omega⟩ a (signToBool (M a y))).toQuantumChannel
          (condVW (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a) y)) (x, v0, w0) (x, v0, w0) =
          if a = aStar ∧ x i0 = 0 then (Fintype.card X : ℂ)⁻¹ else 0 := by
      intro a
      rw [cqOfVWBlocks_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h), hbp_step]
      split_ifs with h1 h2 h3
      · rcases h1 with ⟨rfl, _⟩
        rw [preparePureHybridChannel_apply, Matrix.smul_apply, Matrix.single_apply,
          ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, rfl⟩ h), smul_eq_mul, mul_one,
          hτ0_a aStar haStar_ne]
        simp only [Matrix.trace, diag_apply, condVW_apply, initialState_apply, ite_true, mul_one,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
        have hcardVW : (Fintype.card (QubitBasis 1) : ℂ) * (Fintype.card (BitSpace 1) : ℂ) = 4 := by
          rw [card_qubitBasis]; norm_num
        push_cast; rw [hcardVW]; ring
      · exfalso
        rcases h1 with ⟨rfl, hb⟩
        rw [hM_aStar x] at hb
        have hx0 : x i0 ≠ 0 := fun h => h2 ⟨rfl, h⟩
        rw [ite_eq_right_iff.mpr (fun h => absurd h hx0), signToBool_neg_one] at hb
        exact Bool.false_ne_true hb
      · exfalso
        rcases h3 with ⟨rfl, hx0⟩
        apply h1
        refine ⟨rfl, ?_⟩
        rw [hM_aStar x, ite_eq_left_iff.mpr (fun h => absurd hx0 h), signToBool_one]
      · rw [preparePureHybridChannel_apply, Matrix.smul_apply, Matrix.single_apply]
        have hne : (v1, w0) ≠ (v0, w0) := fun h => hv01 (Prod.mk.inj h).1.symm
        simp [hne]
    rw [Finset.sum_congr rfl fun a _ => hterm a]
    by_cases hx0 : x i0 = 0
    · simp only [hx0, and_true, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hx0]
  have hcard_x0 : (Finset.univ.filter fun x : X => x i0 = 0).card = 2 ^ (N - 1) := by
    have h1 : (Finset.univ.filter fun x : X => x i0 = 0).card =
        Fintype.card {x : X // x i0 = 0} := by rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr (zeroCoord0Equiv N hN1), card_fin_zmod2_nat]
  have htr1 : (condXOfVec (truncTau bp M ℓ r 1 le_rfl) ev0 w0).trace.re =
      (1 / 2 : ℝ) * (Fintype.card X : ℝ)⁻¹ := by
    have hre : ∀ x : X, (condXOfVec (truncTau bp M ℓ r 1 le_rfl) ev0 w0 x x).re =
        if x i0 = 0 then (Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ else 0 := fun x => by
      rw [hcond1_diag x]; split_ifs <;> simp
    simp only [Matrix.trace, diag_apply, Complex.re_sum, hre, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.univ.filter fun x : X => x i0 = 0).card = 2 ^ (N - 1) from hcard_x0,
      Nat.cast_pow, Nat.cast_ofNat, hcardX_nat]
    have h2 : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [pow_succ']
    rw [h2]
    have hne : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
    field_simp [hne]
  have htr1_pos : 0 < (condXOfVec (truncTau bp M ℓ r 1 le_rfl) ev0 w0).trace.re := by
    rw [htr1]; positivity
  have hlhs_eq : realInner (inducedDist (truncTau bp M ℓ r 1 le_rfl) ev0 w0) P =
      2 * (2 : ℝ) ^ (-n) := by
    rw [realInner_eq_sum]
    have hterm : ∀ x : X,
        inducedDist (truncTau bp M ℓ r 1 le_rfl) ev0 w0 x * P x =
          if x ∈ S then 2 * (Fintype.card X : ℝ)⁻¹ * ((2 : ℝ) ^ (N - K))⁻¹ else 0 := by
      intro x
      by_cases hxS : x ∈ S
      · have hx0 : x i0 = 0 := (Finset.mem_filter.mp hxS).2 ⟨0, hK1⟩
        simp only [hxS, ite_true, P, inducedDist_apply, hcond1_diag, hx0, htr1]
        have hne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
        have hre : ((Fintype.card X : ℂ)⁻¹ * (Fintype.card X : ℂ)⁻¹).re =
            (Fintype.card X : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ := by simp
        rw [hre]
        field_simp [hne]
      · simp [P, hxS]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS_card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, h2n]
    have hne : (2 : ℝ) ^ (N - K) ≠ 0 := by positivity
    field_simp [hne]
  -- Bound bad events at `t = 0`: only `a` with `a_hi = 0` can be bad (`≤ 2^K` values).
  let BadSupp : Finset X :=
    Finset.univ.filter fun a : X => ∀ j : Fin (N - K), a ⟨K + j.val, by omega⟩ = 0
  have hBadSupp_card : BadSupp.card = 2 ^ K := by
    have h1 : BadSupp.card =
        Fintype.card {a : X // ∀ j : Fin (N - K), a ⟨K + j.val, by omega⟩ = 0} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr (zeroSuffixEquiv N K hKN), card_fin_zmod2_nat]
  have hnot_bad_of_notin : ∀ (a : X) (w' : BitSpace 1), a ∉ BadSupp →
      ¬ IsBadEvent M (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a) P r w' a := by
    intro a w' ha_not hbad
    have ha0 : a ≠ 0 := by
      intro h0; subst h0
      exact ha_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩)
    rw [hτ0_a a ha0, isBadEvent_iff] at hbad
    obtain ⟨u, _, hpos_u, _, hMa⟩ := hbad
    have hsig_eq : inducedDist (sigmaOfTau (initialState X 1 1) P) u w' = P := by
      funext x
      have hdist_u := hinit_dist u w' hpos_u
      have hip : realInner (inducedDist (initialState X 1 1) u w') P = (Fintype.card X : ℝ)⁻¹ := by
        rw [hdist_u, realInner_eq_sum, ← Finset.mul_sum, hP_dist.2, mul_one]
      have hip_pos : 0 < realInner (inducedDistBip (condXV (initialState X 1 1) w') u) P := by
        rw [← inducedDist_eq_inducedDistBip, hip]; positivity
      rw [inducedDist_eq_inducedDistBip, condXV_sigmaOfTau,
        inducedDistBip_sigmaBipOfTau (condXV (initialState X 1 1) w') hP_dist.1 u
          (by rwa [← condXOfVec_eq_condXOfVecBip]) hip_pos,
        ← inducedDist_eq_inducedDistBip, hip, hdist_u]
      have hne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      field_simp [hne]
    rw [hsig_eq] at hMa
    have hip_Ma : realInner (M a) P = 0 := by
      rw [realInner_eq_sum]
      have h1 : ∑ x : X, M a x * P x =
          ((2 : ℝ) ^ (N - K))⁻¹ * ∑ x ∈ S, (-1 : ℝ) ^ (a ⬝ᵥ x).val := by
        rw [Finset.mul_sum]
        have h2 : ∑ x : X, M a x * P x =
            ∑ x : X, if x ∈ S then ((2 : ℝ) ^ (N - K))⁻¹ * (-1 : ℝ) ^ (a ⬝ᵥ x).val else 0 :=
          Finset.sum_congr rfl fun x _ => by simp only [P, M, walshHadamard]; split_ifs <;> ring
        rw [h2, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1]
      let aHi : Fin (N - K) → ZMod 2 := fun j => a ⟨K + j.val, by omega⟩
      have haHi_ne : aHi ≠ 0 := by
        intro h0
        exact ha_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => congrFun h0 j⟩)
      have hsumS : ∑ x ∈ S, (-1 : ℝ) ^ (a ⬝ᵥ x).val =
          ∑ y : Fin (N - K) → ZMod 2, (-1 : ℝ) ^ (y ⬝ᵥ aHi).val := by
        have hsub : ∑ x ∈ S, (-1 : ℝ) ^ (a ⬝ᵥ x).val =
            ∑ x : {x : X // ∀ i : Fin K, x ⟨i.val, by omega⟩ = 0},
              (-1 : ℝ) ^ (a ⬝ᵥ x.1).val := by
          exact Finset.sum_subtype S (fun x => Finset.mem_filter.trans
            ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩) _
        rw [hsub]
        refine Fintype.sum_equiv (zeroPrefixEquiv N K hKN) _ _ fun x => ?_
        congr 2
        have hdot_split : a ⬝ᵥ x.1 = zeroPrefixEquiv N K hKN x ⬝ᵥ aHi := by
          simp only [dotProduct]
          have hsplit : ∑ i : Fin N, a i * x.1 i =
              (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < K), a i * x.1 i) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < K), a i * x.1 i) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          rw [hsplit]
          have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < K), a i * x.1 i = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hlt : i.val < K := (Finset.mem_filter.mp hi).2
              have hx0 : x.1 i = 0 := x.2 ⟨i.val, hlt⟩
              rw [hx0, mul_zero]
          rw [hlo, zero_add]
          symm
          refine Finset.sum_nbij (fun j : Fin (N - K) => (⟨K + j.val, by omega⟩ : Fin N))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
            (fun j1 _ j2 _ h => Fin.ext (by
              have := congrArg Fin.val h; dsimp only at this; omega))
            (fun i hi => by
              have hge : K ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val - K, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
              dsimp only; omega)
            (fun j _ => by dsimp only [zeroPrefixEquiv, aHi]; exact mul_comm _ _)
        rw [hdot_split]
      rw [hsumS, Matrix.sum_neg_one_pow_val_dotProduct aHi,
        ite_eq_right_iff.mpr (fun h => absurd h haHi_ne), mul_zero]
    rw [hip_Ma, abs_zero] at hMa
    have : (0 : ℝ) < (2 : ℝ) ^ (-r) := by positivity
    linarith
  have hcondXV_sum : ∀ (f : Fin 2 → Matrix (X × (QubitBasis 1 × BitSpace 1))
      (X × (QubitBasis 1 × BitSpace 1)) ℂ) (w : BitSpace 1),
      (condXV (∑ β : Fin 2, f β) w).trace.re = ∑ β : Fin 2, (condXV (f β) w).trace.re := by
    intro f w
    simp only [Matrix.trace, diag_apply, condXV_apply, Matrix.sum_apply, Complex.re_sum]
    exact Finset.sum_comm
  -- Compute bounds on `P^{τ^{(1)}}_{B|w0}(1)` and conclude strict violation of Lemma 5.3!
  set τB1 := tauWithBadnessBlock bp M ℓ r P 1 le_rfl
  have htr_B1_1 : (condXV (τB1 ⟨1, by omega⟩) w0).trace.re ≤ (2 : ℝ) ^ (-1770 : ℝ) := by
    have hle_tot : (condXV (τB1 ⟨1, by omega⟩) w0).trace.re ≤ (τB1 ⟨1, by omega⟩).trace.re := by
      have hcq := (tauWithBadnessBlock_properties bp M ℓ r P 1 le_rfl).1 ⟨1, by omega⟩
      rw [trace_eq_sum_condXV, Complex.re_sum]
      exact Finset.single_le_sum (f := fun w => (condXV (τB1 ⟨1, by omega⟩) w).trace.re)
        (fun w _ => (Complex.nonneg_iff.mp
          (posSemidef_condXV hcq.partialDensity.posSemidef w).trace_nonneg).1) (Finset.mem_univ w0)
    -- At `t = 0`, `tauWithBadnessBlock 0 1 = 0`, so at `t = 1`, only bad `a ∈ BadSupp` contribute.
    have htot_eq : (τB1 ⟨1, by omega⟩).trace.re ≤ (BadSupp.card : ℝ) / (Fintype.card X : ℝ) := by
      set τB0 := tauWithBadnessBlock bp M ℓ r P 0 (Nat.zero_le 1)
      set τA0 : X → _ := fun a => truncTauA bp M ℓ r 0 (Nat.zero_le 1) a
      have hB0_props := tauWithBadnessBlock_properties bp M ℓ r P 0 (Nat.zero_le 1)
      have hB0_1 : τB0 ⟨1, by omega⟩ = 0 := hB0_props.2.1 ⟨1, by omega⟩ (by simp)
      have hdist_1 : ∀ w, badnessDistW τB0 w ⟨1, by omega⟩ = 0 := fun w => by
        rw [badnessDistW_apply, hB0_1]
        have hcz : condXV (0 : Matrix (X × (QubitBasis 1 × BitSpace 1))
            (X × (QubitBasis 1 × BitSpace 1)) ℂ) w = 0 := by ext p q'; simp [condXV_apply]
        simp [hcz]
      have htr_exp : (τB1 ⟨1, by omega⟩).trace.re = (Fintype.card X : ℝ)⁻¹ * ∑ a : X,
          ((tauWithBadnessBlockAB M P r τB0 (τA0 a) a true ⟨1, by omega⟩).trace.re +
           (tauWithBadnessBlockAB M P r τB0 (τA0 a) a false ⟨1, by omega⟩).trace.re) := by
        simp only [τB1, tauWithBadnessBlock_succ]
        have hinv : ((Fintype.card X : ℂ)⁻¹) = (((Fintype.card X : ℝ)⁻¹ : ℝ) : ℂ) := by simp
        rw [hinv, trace_smul, trace_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [trace_add, Complex.add_re]
        have htp : ∀ b, (applyOnVW (bp.step ⟨0, by omega⟩ a b).toQuantumChannel
            (tauWithBadnessBlockAB M P r τB0 (τA0 a) a b ⟨1, by omega⟩)).trace =
            (tauWithBadnessBlockAB M P r τB0 (τA0 a) a b ⟨1, by omega⟩).trace := by
          intro b
          rw [trace_eq_sum_condVW,
            trace_eq_sum_condVW (tauWithBadnessBlockAB M P r τB0 (τA0 a) a b ⟨1, by omega⟩)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [condVW_applyOnVW, (bp.step ⟨0, by omega⟩ a b).toQuantumChannel.trace_eq]
        rw [htp true, htp false]
      rw [htr_exp, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      have ha_le : ∀ a : X,
          (tauWithBadnessBlockAB M P r τB0 (τA0 a) a true ⟨1, by omega⟩).trace.re +
          (tauWithBadnessBlockAB M P r τB0 (τA0 a) a false ⟨1, by omega⟩).trace.re ≤
            if a ∈ BadSupp then 1 else 0 := by
        intro a
        have hsum_tf : ∀ w : BitSpace 1,
            (condXV (tauWithBadnessBlockAB M P r τB0 (τA0 a) a true ⟨1, by omega⟩) w).trace.re +
            (condXV (tauWithBadnessBlockAB M P r τB0 (τA0 a) a false ⟨1, by omega⟩) w).trace.re =
              badnessDistW τB0 w (if IsBadEvent M (τA0 a) P r w a then
                unShiftBad 1 ⟨1, by omega⟩ else ⟨1, by omega⟩) * (condXV (τA0 a) w).trace.re := by
          intro w
          simp only [Matrix.trace, diag_apply, Complex.re_sum, Fintype.sum_prod_type,
            ← Finset.sum_add_distrib]
          have hx_eq : ∀ x : X, ∀ i : QubitBasis 1,
              (condXV (tauWithBadnessBlockAB M P r τB0 (τA0 a) a true ⟨1, by omega⟩) w
                  (x, i) (x, i)).re +
              (condXV (tauWithBadnessBlockAB M P r τB0 (τA0 a) a false ⟨1, by omega⟩) w
                  (x, i) (x, i)).re =
                badnessDistW τB0 w (if IsBadEvent M (τA0 a) P r w a then
                  unShiftBad 1 ⟨1, by omega⟩ else ⟨1, by omega⟩) *
                  (condXV (τA0 a) w (x, i) (x, i)).re := by
            intro x i
            rw [condXV_tauWithBadnessBlockAB, condXV_tauWithBadnessBlockAB,
              condXV_apply, condXV_apply, tauABOf_apply, tauABOf_apply]
            simp only [and_self, ite_true]
            have hcv : ∀ β', condV (tauWithBadnessBlockA τB0 (τA0 a) β') x w i i =
                ((badnessDistW τB0 w β' : ℝ) : ℂ) * condXV (τA0 a) w (x, i) (x, i) := fun β' => by
              have h1 := congrFun (congrFun
                (condXV_tauWithBadnessBlockA τB0 (τA0 a) β' w) (x, i)) (x, i)
              simpa [condV_apply, condXV_apply, Matrix.smul_apply, smul_eq_mul] using h1
            cases signToBool (M a x) <;>
              simp [hcv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          simp_rw [hx_eq, ← Finset.mul_sum]
          rfl
        rw [trace_eq_sum_condXV, trace_eq_sum_condXV, Complex.re_sum, Complex.re_sum,
          ← Finset.sum_add_distrib]
        simp_rw [hsum_tf]
        by_cases ha : a ∈ BadSupp
        · simp only [ha, ite_true]
          have hdist_le1 : ∀ w β', badnessDistW τB0 w β' ≤ 1 := fun w β' => by
            rw [badnessDistW_apply, hB0_props.2.2]
            have htr_nn : 0 ≤ (condXV (truncTau bp M ℓ r 0 (Nat.zero_le 1)) w).trace.re :=
              (Complex.nonneg_iff.mp (posSemidef_condXV
                (truncTau_isCQSystem bp M ℓ r 0
                  (Nat.zero_le 1)).partialDensity.posSemidef w).trace_nonneg).1
            by_cases hpos : 0 < (condXV (truncTau bp M ℓ r 0 (Nat.zero_le 1)) w).trace.re
            · rw [div_le_one hpos, ← hB0_props.2.2, hcondXV_sum]
              exact Finset.single_le_sum (f := fun β'' => (condXV (τB0 β'') w).trace.re)
                (fun β'' _ => (Complex.nonneg_iff.mp
                  (posSemidef_condXV (hB0_props.1 β'').partialDensity.posSemidef w).trace_nonneg).1)
                (Finset.mem_univ β')
            · have h0 : (condXV (truncTau bp M ℓ r 0 (Nat.zero_le 1)) w).trace.re = 0 := by
                linarith
              rw [h0, div_zero]; norm_num
          calc ∑ w : BitSpace 1, badnessDistW τB0 w _ * (condXV (τA0 a) w).trace.re
              ≤ ∑ w : BitSpace 1, 1 * (condXV (τA0 a) w).trace.re :=
                Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hdist_le1 w _)
                  (Complex.nonneg_iff.mp (posSemidef_condXV (truncTauA_isCQSystem bp M ℓ r 0
                    (Nat.zero_le 1) a).partialDensity.posSemidef w).trace_nonneg).1
            _ = (τA0 a).trace.re := by simp [← Complex.re_sum, ← trace_eq_sum_condXV]
            _ ≤ 1 := (truncTauA_isCQSystem bp M ℓ r 0 (Nat.zero_le 1) a).partialDensity.trace_le_one
        · simp only [ha, ite_false]
          have hzero : ∑ w : BitSpace 1,
              badnessDistW τB0 w (if IsBadEvent M (τA0 a) P r w a then
                unShiftBad 1 ⟨1, by omega⟩ else ⟨1, by omega⟩) * (condXV (τA0 a) w).trace.re = 0 :=
            Finset.sum_eq_zero fun w _ => by
              rw [ite_eq_right_iff.mpr (fun h => absurd h (hnot_bad_of_notin a w ha)),
                hdist_1 w, zero_mul]
          rw [hzero]
      calc ∑ a : X, ((tauWithBadnessBlockAB M P r τB0 (τA0 a) a true ⟨1, by omega⟩).trace.re +
              (tauWithBadnessBlockAB M P r τB0 (τA0 a) a false ⟨1, by omega⟩).trace.re)
          ≤ ∑ a : X, if a ∈ BadSupp then (1 : ℝ) else 0 := Finset.sum_le_sum fun a _ => ha_le a
        _ = (BadSupp.card : ℝ) := by simp
    refine hle_tot.trans (htot_eq.trans ?_)
    rw [hBadSupp_card, hcardX, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), hK_r, hN_r]
    norm_num
  have htr_tot_w0 : (1 / 2 : ℝ) ≤ (condXV (∑ β : Fin 2, τB1 β) w0).trace.re := by
    rw [(tauWithBadnessBlock_properties bp M ℓ r P 1 le_rfl).2.2]
    have htr_all : (condXV (truncTau bp M ℓ r 1 le_rfl) w0).trace.re =
        (truncTau bp M ℓ r 1 le_rfl).trace.re := by
      have hw1_zero : ∀ w : BitSpace 1, w ≠ w0 →
          (condXV (truncTau bp M ℓ r 1 le_rfl) w).trace.re = 0 := by
        intro w hw
        have hblk : condXV (truncTau bp M ℓ r 1 le_rfl) w = 0 := by
          ext ⟨x, i⟩ ⟨x', j⟩
          rw [condXV_apply, truncTau_succ, evolveStepFamily_apply, Matrix.zero_apply]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
          rw [cqOfVWBlocks_apply]
          by_cases hx : x = x'
          · subst hx
            simp only [ite_true, hbp_step]
            split_ifs
            · rw [preparePureHybridChannel_apply, Matrix.smul_apply, Matrix.single_apply]
              have hv0w : ¬ ((v0, w0) = (i, w) ∧ (v0, w0) = (j, w)) :=
                fun ⟨h1, _⟩ => hw (Prod.mk.inj h1).2.symm
              simp only [hv0w, ↓reduceIte, smul_zero]
            · rw [preparePureHybridChannel_apply, Matrix.smul_apply, Matrix.single_apply]
              have hv1w : ¬ ((v1, w0) = (i, w) ∧ (v1, w0) = (j, w)) :=
                fun ⟨h1, _⟩ => hw (Prod.mk.inj h1).2.symm
              simp only [hv1w, ↓reduceIte, smul_zero]
          · simp [hx]
        rw [hblk, trace_zero, Complex.zero_re]
      rw [trace_eq_sum_condXV, Complex.re_sum, Finset.sum_eq_single w0]
      · intro w _ hw; exact hw1_zero w hw
      · intro h; exact absurd (Finset.mem_univ w0) h
    rw [htr_all, truncTau_succ]
    have htr_ev : (evolveStepFamily M (bp.step ⟨0, by omega⟩)
        (fun a => truncTauA bp M ℓ r 0 (Nat.zero_le 1) a)).trace.re =
        (Fintype.card X : ℝ)⁻¹ * ∑ a : X, (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a).trace.re := by
      have hinv : ((Fintype.card X : ℂ)⁻¹) = (((Fintype.card X : ℝ)⁻¹ : ℝ) : ℂ) := by simp
      have h1 : evolveStepFamily M (bp.step ⟨0, by omega⟩)
          (fun a => truncTauA bp M ℓ r 0 (Nat.zero_le 1) a) =
          (((Fintype.card X : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : X, cqOfVWBlocks fun x =>
            (bp.step ⟨0, by omega⟩ a (signToBool (M a x))).toQuantumChannel
              (condVW (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a) x) := by
        ext p q'
        rw [evolveStepFamily_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hinv]
      rw [h1, trace_smul, trace_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [trace_eq_sum_condVW, trace_eq_sum_condVW (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a)]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      have hc : condVW (cqOfVWBlocks fun y =>
          (bp.step ⟨0, by omega⟩ a (signToBool (M a y))).toQuantumChannel
            (condVW (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a) y)) x =
          (bp.step ⟨0, by omega⟩ a (signToBool (M a x))).toQuantumChannel
            (condVW (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a) x) := by
        ext p q'; simp [condVW_apply, cqOfVWBlocks_apply]
      rw [hc, (bp.step ⟨0, by omega⟩ a (signToBool (M a x))).toQuantumChannel.trace_eq]
    rw [htr_ev]
    have htr_init : (initialState X 1 1).trace.re = 1 := by
      simp only [Matrix.trace, diag_apply, initialState_apply, ite_true, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
      have hcardVW : (Fintype.card (QubitBasis 1) : ℂ) * (Fintype.card (BitSpace 1) : ℂ) = 4 := by
        rw [card_qubitBasis]; norm_num
      have hne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hval : ((Fintype.card X : ℂ) * ((Fintype.card (QubitBasis 1) : ℂ) *
          (Fintype.card (BitSpace 1) : ℂ))) *
          ((Fintype.card X : ℂ)⁻¹ * ((2 : ℂ) ^ 1)⁻¹ * ((2 : ℂ) ^ 1)⁻¹) = 1 := by
        rw [hcardVW]; field_simp [hne]; ring
      have hre := congrArg Complex.re hval
      simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hre
    have hsum_ge : (Fintype.card X : ℝ) - 1 ≤
        ∑ a : X, (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a).trace.re := by
      have h1 : ∑ a ∈ Finset.univ.erase (0 : X),
            (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a).trace.re ≤
          ∑ a : X, (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a).trace.re :=
        Finset.sum_le_univ_sum_of_nonneg fun a =>
          (Complex.nonneg_iff.mp (truncTauA_isCQSystem bp M ℓ r 0
            (Nat.zero_le 1) a).partialDensity.posSemidef.trace_nonneg).1
      have h2 : ∑ a ∈ Finset.univ.erase (0 : X),
            (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a).trace.re = (Fintype.card X : ℝ) - 1 := by
        have hcongr : ∀ a ∈ Finset.univ.erase (0 : X),
            (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a).trace.re = 1 := fun a ha => by
          rw [hτ0_a a (Finset.ne_of_mem_erase ha), htr_init]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub (by
            have : 1 ≤ Fintype.card X := Fintype.card_pos; exact this), Nat.cast_one]
      linarith
    have hcard_ge2 : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by
      rw [hcardX, hN_r]
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := by linarith
    calc (1 / 2 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹ * ((Fintype.card X : ℝ) - 1) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hcard_pos]; linarith
      _ ≤ (Fintype.card X : ℝ)⁻¹ * ∑ a : X, (truncTauA bp M ℓ r 0 (Nat.zero_le 1) a).trace.re :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hcard_pos.le)
  have hp1_le : badnessDistW τB1 w0 ⟨1, by omega⟩ ≤ 1 / 10 := by
    rw [badnessDistW_apply]
    have h2 : (2 : ℝ) ^ (-1770 : ℝ) ≤ 1 / 20 := by
      calc (2 : ℝ) ^ (-1770 : ℝ) ≤ (2 : ℝ) ^ (-5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ 1 / 20 := by
            rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
              Real.rpow_natCast]
            norm_num
    calc (condXV (τB1 ⟨1, by omega⟩) w0).trace.re / (condXV (∑ β : Fin 2, τB1 β) w0).trace.re
        ≤ (1 / 20 : ℝ) / (1 / 2 : ℝ) :=
          (div_le_div_of_nonneg_right (htr_B1_1.trans h2) (by linarith)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) htr_tot_w0)
      _ = 1 / 10 := by norm_num
  have hsum_dist : badnessDistW τB1 w0 ⟨0, by omega⟩ + badnessDistW τB1 w0 ⟨1, by omega⟩ = 1 := by
    simp only [badnessDistW_apply, ← add_div]
    have hsum : (condXV (τB1 ⟨0, by omega⟩) w0).trace.re +
        (condXV (τB1 ⟨1, by omega⟩) w0).trace.re = (condXV (∑ β : Fin 2, τB1 β) w0).trace.re := by
      rw [hcondXV_sum, Fin.sum_univ_two]; rfl
    rw [hsum, div_self (by linarith)]
  have h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-r) := by
    have h2r : (2 : ℝ) ^ (-r) ≤ 1 / 64 := by
      rw [hr_eq]
      calc (2 : ℝ) ^ (-(19 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-6 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 64 := by
            rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
              Real.rpow_natCast]
            norm_num
    linarith
  have h1mr_pow : (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ))) ≤ 4 / 3 := by
    have h2r : (2 : ℝ) ^ (-r) ≤ 1 / 64 := by
      rw [hr_eq]
      calc (2 : ℝ) ^ (-(19 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-6 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 64 := by
            rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
              Real.rpow_natCast]
            norm_num
    have h1mr_ge : (63 / 64 : ℝ) ≤ 1 - (2 : ℝ) ^ (-r) := by linarith
    have hcube : (3 / 4 : ℝ) ≤ (1 - (2 : ℝ) ^ (-r)) ^ (3 : ℕ) := by
      calc (3 / 4 : ℝ) ≤ (63 / 64 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (1 - (2 : ℝ) ^ (-r)) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h1mr_ge 3
    have heq : (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ))) = ((1 - (2 : ℝ) ^ (-r)) ^ (3 : ℕ))⁻¹ := by
      rw [show -(3 * (1 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1mr_pos.le,
        Real.rpow_natCast]
    rw [heq, inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 4 / 3)]
    linarith
  have hrhs_lt : (∑ β : Fin 2, badnessDistW τB1 w0 β * (2 : ℝ) ^ β.val * (2 : ℝ) ^ (-n) *
      (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ)))) <
      realInner (inducedDist (truncTau bp M ℓ r 1 le_rfl) ev0 w0) P := by
    rw [hlhs_eq, Fin.sum_univ_two]
    have hsum2 : badnessDistW τB1 w0 0 * (2 : ℝ) ^ (0 : ℕ) +
        badnessDistW τB1 w0 1 * (2 : ℝ) ^ (1 : ℕ) = 1 + badnessDistW τB1 w0 ⟨1, by omega⟩ := by
      have h0 : (0 : Fin 2) = ⟨0, by omega⟩ := rfl
      have h1 : (1 : Fin 2) = ⟨1, by omega⟩ := rfl
      rw [h0, h1]
      linarith
    have hfac : badnessDistW τB1 w0 0 * (2 : ℝ) ^ (0 : Fin 2).val * (2 : ℝ) ^ (-n) *
          (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ))) +
        badnessDistW τB1 w0 1 * (2 : ℝ) ^ (1 : Fin 2).val * (2 : ℝ) ^ (-n) *
          (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ))) =
        (1 + badnessDistW τB1 w0 ⟨1, by omega⟩) *
          (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ))) * (2 : ℝ) ^ (-n) := by
      have hval0 : (0 : Fin 2).val = 0 := rfl
      have hval1 : (1 : Fin 2).val = 1 := rfl
      rw [hval0, hval1]
      calc _ = (badnessDistW τB1 w0 0 * (2 : ℝ) ^ (0 : ℕ) +
            badnessDistW τB1 w0 1 * (2 : ℝ) ^ (1 : ℕ)) *
            (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ))) * (2 : ℝ) ^ (-n) := by ring
        _ = _ := by rw [hsum2]
    rw [hfac]
    have hprod : (1 + badnessDistW τB1 w0 ⟨1, by omega⟩) *
        (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ))) < 2 := by
      have hp1_nn : 0 ≤ badnessDistW τB1 w0 ⟨1, by omega⟩ := by
        rw [badnessDistW_apply]
        have hcq := (tauWithBadnessBlock_properties bp M ℓ r P 1 le_rfl).1 ⟨1, by omega⟩
        exact div_nonneg
          (Complex.nonneg_iff.mp
            (posSemidef_condXV hcq.partialDensity.posSemidef w0).trace_nonneg).1
          (by linarith)
      calc (1 + badnessDistW τB1 w0 ⟨1, by omega⟩) * (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ)))
          ≤ (1 + 1 / 10) * (4 / 3) :=
            mul_le_mul (by linarith) h1mr_pow (Real.rpow_nonneg h1mr_pos.le _) (by norm_num)
        _ < 2 := by norm_num
    exact mul_lt_mul_of_pos_right hprod (by positivity)
  have hT_cond : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r - 2) := by
    rw [hr_eq]
    calc ((1 : ℕ) : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((19 / 2 : ℝ) - 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h700 : (700 : ℝ) ≤ Real.logb 2 (Fintype.card X) := by
    rw [show Real.logb 2 (Fintype.card X) = n from rfl, hn_eq]; norm_num
  exact ⟨bp, P, ev0, w0, walshHadamard_isSignMatrix N,
    walshHadamard_isL2Extractor (by rw [hN_r]; norm_num),
    by norm_num, by norm_num, by norm_num, h700, by norm_num,
    by rw [hr_eq]; norm_num, hT_cond, hP_dist, hP_l2_lo, hP_l2_hi, hev0_norm, htr1_pos, hrhs_lt⟩

/-- **Disproof of literal Lemma 5.3** (`lemma:ipbound`, `main.tex:868-871`):
under all standing hypotheses of Theorem 4.1 (`thm:main`, `main.tex:384-388`) and
`2^ℓ · 2^{-n/2} ≤ ‖P‖₂ ≤ 4 · 2^ℓ · 2^{-n/2}` (`main.tex:725`), on the concrete parity learning
instance `X = A = 𝔽₂^2000`, `M = walshHadamard 2000`, `k' = 20`, `ℓ' = 700`, `r' = 200`,
`q = 1`, `m = 1`, `T = 1`, there exist a hybrid branching program `bp`, a target distribution `P`,
a unit vector `v`, and classical state `w` such that `Tr[τ^{(1)}_{X|v,w}] > 0` yet
`∑_β P^{τ^{(1)}}_{B|w}(β) · 2^β · 2^{-n} · (1 - 2^{-r})^{-3} < ⟨P^{τ^{(1)}}_{X|v,w}, P⟩`. -/
theorem lemma_ipbound_counterexample :
    let X := Fin 2000 → ZMod 2
    let M := walshHadamard 2000
    let r := paramR 20 700 200
    let ℓ := paramL 20 700 200
    let n := Real.logb 2 (Fintype.card X)
    ∃ (bp : HybridBranchingProgram X X 1 1 1) (P : X → ℝ)
      (v : EuclideanSpace ℂ (QubitBasis 1)) (w : BitSpace 1),
      -- All standing hypotheses of Theorem 4.1 and Section 5.1 hold:
      IsSignMatrix M ∧
      IsL2Extractor M 20 700 200 ∧
      (15 : ℝ) ≤ 20 ∧ (660 : ℝ) ≤ 700 ∧ (28 : ℝ) ≤ 200 ∧
      (700 : ℝ) ≤ n ∧
      ((1 : ℕ) : ℝ) ≤ (20 - 1) * 700 / 44 ∧
      ((1 : ℕ) : ℝ) ≤ r - 7 ∧
      ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r - 2) ∧
      IsDistribution P ∧
      (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2) ≤ vecL2Norm P ∧
      vecL2Norm P ≤ 4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2) ∧
      ‖v‖ = 1 ∧
      0 < (condXOfVec (truncTau bp M ℓ r 1 le_rfl) v w).trace.re ∧
      -- Literal Lemma 5.3 fails strictly at `t = 1`:
      (∑ β : Fin 2, badnessDistW (tauWithBadnessBlock bp M ℓ r P 1 le_rfl) w β *
        (2 : ℝ) ^ β.val * (2 : ℝ) ^ (-n) * (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (1 : ℝ)))) <
        realInner (inducedDist (truncTau bp M ℓ r 1 le_rfl) v w) P :=
  lemma_ipbound_counterexample_of_eq 2000 230 rfl rfl

end NonVacuityAndCounterexample

end Papers.arxiv_2303_00209
