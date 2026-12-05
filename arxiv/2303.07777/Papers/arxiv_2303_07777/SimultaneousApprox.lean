module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valérie Berthé, Karma Dajani, Charlene
   Kalle, Ela Krawczyk, Hamide Suluyer (H. Kuru), Andrea Thevis, "Rational approximations,
   multidimensional continued fractions and lattice reduction", arXiv:2303.07777,
   https://arxiv.org/abs/2303.07777. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2303_07777.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Simultaneous Diophantine Approximation, LLL Lattices, Furstenberg Cones, and Unimodular Maps

Formalizes foundational results from Berthé–Dajani–Kalle–Krawczyk–Kuru–Thevis (arXiv:2303.07777)
under standard Lean axioms: Gauss cocycle unimodularity and projective step identity, Dirichlet's
simultaneous approximation theorem and infinitude, approximation lattice and diagonal flow
determinants, LLL short-vector estimates, Furstenberg's nested cones theorem (with non-vacuity
witness), `SL(3, ℕ)` indecomposability of `M_n` (`n ≥ 3`), and unimodular CF iteration.
-/

namespace Papers.arxiv_2303_07777

open scoped Matrix Topology
open Set Filter Function

/-! ### Private Helpers -/

private lemma matSeqProd_add {d : ℕ} {R : Type*} [CommRing R]
    (M : ℕ → Matrix (Fin d) (Fin d) R) (a r : ℕ) :
    matSeqProd M (a + r) = matSeqProd M a * matSeqProd (fun s => M (a + s)) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show a + (r + 1) = (a + r) + 1 by omega, matSeqProd_succ, matSeqProd_succ, ih,
      Matrix.mul_assoc]
private lemma matSeqProd_split {d : ℕ} {R : Type*} [CommRing R]
    (M : ℕ → Matrix (Fin d) (Fin d) R) {a b : ℕ} (hab : a ≤ b) :
    matSeqProd M b = matSeqProd M a * matRangeProd M a b := by
  rw [matRangeProd_def, ← matSeqProd_add, Nat.add_sub_cancel' hab]
private lemma matRangeProd_split {d : ℕ} {R : Type*} [CommRing R]
    (M : ℕ → Matrix (Fin d) (Fin d) R) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    matRangeProd M a c = matRangeProd M a b * matRangeProd M b c := by
  rw [matRangeProd_def, matRangeProd_def, matRangeProd_def,
    show c - a = (b - a) + (c - b) by omega, matSeqProd_add]
  exact congrArg (matSeqProd (fun r => M (a + r)) (b - a) * ·)
    (congrArg (fun f => matSeqProd f (c - b)) (funext fun s => congrArg M (by omega)))
private lemma matSeqProd_nonneg {d : ℕ} (M : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ n i j, 0 ≤ M n i j) (n : ℕ) (i j : Fin d) : 0 ≤ matSeqProd M n i j := by
  induction n generalizing i j with
  | zero => rw [matSeqProd_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [matSeqProd_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hM n k j)
private lemma matRangeProd_nonneg {d : ℕ} (M : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ n i j, 0 ≤ M n i j) (a b : ℕ) (i j : Fin d) : 0 ≤ matRangeProd M a b i j :=
  matRangeProd_def M a b ▸ matSeqProd_nonneg (fun r => M (a + r)) (fun r => hM (a + r)) (b - a) i j
private lemma mulVec_mem_posOrthant {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {v : Fin d → ℝ} (hv : v ∈ posOrthant d) : A *ᵥ v ∈ posOrthant d :=
  mem_posOrthant.2 fun i => by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (mem_posOrthant.1 hv k)
private lemma mulVec_ratio_preserve {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : ∀ i j, 0 ≤ Q i j) {w₁ w₂ : Fin d → ℝ} {α β : ℝ}
    (h : ∀ i, α * w₂ i ≤ w₁ i ∧ w₁ i ≤ β * w₂ i) (i : Fin d) :
    α * (Q *ᵥ w₂) i ≤ (Q *ᵥ w₁) i ∧ (Q *ᵥ w₁) i ≤ β * (Q *ᵥ w₂) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => by
      simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (h k).1 (hQ i k),
    Finset.sum_le_sum fun k _ => by
      simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (h k).2 (hQ i k)⟩
private lemma sum_pos_of_posOrthant_ne_zero {d : ℕ} {v : Fin d → ℝ}
    (hv : v ∈ posOrthant d) (hne : v ≠ 0) : 0 < ∑ k : Fin d, v k := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, v i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  have hnn := mem_posOrthant.1 hv
  exact lt_of_lt_of_le (lt_of_le_of_ne (hnn i₀) (Ne.symm hi₀))
    (Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i₀))
private lemma mulVec_bounds_of_entry_bounds {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {m Mmax : ℝ}
    (hB : ∀ i j, m ≤ B i j ∧ B i j ≤ Mmax) {v : Fin d → ℝ} (hv : v ∈ posOrthant d) (i : Fin d) :
    m * ∑ k, v k ≤ (B *ᵥ v) i ∧ (B *ᵥ v) i ≤ Mmax * ∑ k, v k := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hB i k).1 (mem_posOrthant.1 hv k),
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hB i k).2 (mem_posOrthant.1 hv k)⟩
private lemma birkhoff_base {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {m Mmax : ℝ}
    (hm : 0 < m) (hmM : m ≤ Mmax) (hB : ∀ i j, m ≤ B i j ∧ B i j ≤ Mmax)
    {u v : Fin d → ℝ} (hu : u ∈ posOrthant d) (hv : v ∈ posOrthant d)
    (hu_ne : u ≠ 0) (hv_ne : v ≠ 0) :
    let c := m / Mmax
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ β / α - 1 = c⁻¹ ^ 2 - 1 ∧
      ∀ i, α * (B *ᵥ v) i ≤ (B *ᵥ u) i ∧ (B *ᵥ u) i ≤ β * (B *ᵥ v) i := by
  intro c
  have hMmax : 0 < Mmax := lt_of_lt_of_le hm hmM
  have hc_pos : 0 < c := div_pos hm hMmax; have hc_le : c ≤ 1 := (div_le_one hMmax).2 hmM
  have hSu : 0 < ∑ k, u k := sum_pos_of_posOrthant_ne_zero hu hu_ne
  have hSv : 0 < ∑ k, v k := sum_pos_of_posOrthant_ne_zero hv hv_ne
  set q := (∑ k, u k) / ∑ k, v k
  refine ⟨c * q, c⁻¹ * q, by positivity,
    mul_le_mul_of_nonneg_right (le_trans hc_le ((one_le_inv₀ hc_pos).2 hc_le)) (by positivity),
    by dsimp [q]; rw [show c⁻¹ * ((∑ k, u k) / ∑ k, v k) / (c * ((∑ k, u k) / ∑ k, v k)) =
      c⁻¹ ^ 2 by field_simp [hc_pos.ne', hSu.ne', hSv.ne']],
    fun i => ?_⟩
  obtain ⟨hBu_lo, hBu_hi⟩ := mulVec_bounds_of_entry_bounds hB hu i
  obtain ⟨hBv_lo, hBv_hi⟩ := mulVec_bounds_of_entry_bounds hB hv i
  exact ⟨le_trans (le_trans (mul_le_mul_of_nonneg_left hBv_hi (by positivity))
      (le_of_eq (by dsimp [c, q]; field_simp [hMmax.ne', hSv.ne']))) hBu_lo,
    le_trans (le_trans hBu_hi (le_of_eq (by dsimp [c, q]; field_simp [hm.ne', hMmax.ne', hSv.ne'])))
      (mul_le_mul_of_nonneg_left hBv_lo (by positivity))⟩
private lemma birkhoff_contract {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {m Mmax : ℝ}
    (hm : 0 < m) (hmM : m ≤ Mmax) (hB : ∀ i j, m ≤ B i j ∧ B i j ≤ Mmax)
    {w₁ w₂ : Fin d → ℝ} (hw₂ : w₂ ∈ posOrthant d) (hw₂_ne : w₂ ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (h : ∀ i, α * w₂ i ≤ w₁ i ∧ w₁ i ≤ β * w₂ i) :
    let c := m / Mmax
    ∃ α' β' : ℝ, 0 < α' ∧ α' ≤ β' ∧ β' / α' - 1 ≤ (1 - c) * (β / α - 1) ∧
      ∀ i, α' * (B *ᵥ w₂) i ≤ (B *ᵥ w₁) i ∧ (B *ᵥ w₁) i ≤ β' * (B *ᵥ w₂) i := by
  intro c
  have hMmax : 0 < Mmax := lt_of_lt_of_le hm hmM
  have hc_pos : 0 < c := div_pos hm hMmax; have hc_le : c ≤ 1 := (div_le_one hMmax).2 hmM
  set S₁ := ∑ k : Fin d, w₁ k; set S₂ := ∑ k : Fin d, w₂ k
  have hS₂ : 0 < S₂ := sum_pos_of_posOrthant_ne_zero hw₂ hw₂_ne; set r := S₁ / S₂
  have hαr : α ≤ r :=
    (le_div_iff₀ hS₂).2 (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => (h k).1)
  have hrβ : r ≤ β :=
    (div_le_iff₀ hS₂).2 (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => (h k).2)
  set α' := (1 - c) * α + c * r; set β' := (1 - c) * β + c * r
  have hα_le_α' : α ≤ α' := by
    have : α = (1 - c) * α + c * α := by ring
    dsimp [α']; linarith [mul_le_mul_of_nonneg_left hαr hc_pos.le]
  have hα'_pos : 0 < α' := lt_of_lt_of_le hα hα_le_α'
  refine ⟨α', β', hα'_pos, ?_, ?_, fun i => ?_⟩
  · dsimp [α', β']; linarith [mul_le_mul_of_nonneg_left hαβ (sub_nonneg.2 hc_le)]
  · rw [show β' / α' - 1 = (β' - α') / α' by field_simp [hα'_pos.ne'],
      show (1 - c) * (β / α - 1) = (1 - c) * (β - α) / α by field_simp [hα.ne'],
      show β' - α' = (1 - c) * (β - α) by dsimp [α', β']; ring]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.2 hc_le) (sub_nonneg.2 hαβ)) hα hα_le_α'
  · have hBw₂_hi : (B *ᵥ w₂) i ≤ Mmax * S₂ := (mulVec_bounds_of_entry_bounds hB hw₂ i).2
    have hsub : ∀ x y : Fin d → ℝ, (∀ k, 0 ≤ x k - y k) →
        m * (∑ k, x k - ∑ k, y k) ≤ ∑ k, B i k * x k - ∑ k, B i k * y k := fun x y hxy => by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        rw [← mul_sub]; exact mul_le_mul_of_nonneg_right (hB i k).1 (hxy k)
    have hlo : c * (r - α) * (B *ᵥ w₂) i ≤ (B *ᵥ w₁) i - α * (B *ᵥ w₂) i := le_trans
      (show c * (r - α) * (B *ᵥ w₂) i ≤ m * (S₁ - α * S₂) from
        le_trans (mul_le_mul_of_nonneg_left hBw₂_hi (mul_nonneg hc_pos.le (sub_nonneg.2 hαr)))
          (le_of_eq (by dsimp [c, r]; field_simp [hMmax.ne', hS₂.ne'])))
      (by simpa [S₁, S₂, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] using
        hsub w₁ (fun k => α * w₂ k) fun k => sub_nonneg.2 (h k).1)
    have hhi : c * (β - r) * (B *ᵥ w₂) i ≤ β * (B *ᵥ w₂) i - (B *ᵥ w₁) i := le_trans
      (show c * (β - r) * (B *ᵥ w₂) i ≤ m * (β * S₂ - S₁) from
        le_trans (mul_le_mul_of_nonneg_left hBw₂_hi (mul_nonneg hc_pos.le (sub_nonneg.2 hrβ)))
          (le_of_eq (by dsimp [c, r]; field_simp [hMmax.ne', hS₂.ne'])))
      (by simpa [S₁, S₂, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] using
        hsub (fun k => β * w₂ k) w₁ fun k => sub_nonneg.2 (h k).2)
    have h1 : α' * (B *ᵥ w₂) i = α * (B *ᵥ w₂) i + c * (r - α) * (B *ᵥ w₂) i := by dsimp [α']; ring
    have h2 : β' * (B *ᵥ w₂) i = β * (B *ᵥ w₂) i - c * (β - r) * (B *ᵥ w₂) i := by dsimp [β']; ring
    exact ⟨by linarith, by linarith⟩
private lemma isCompact_cone_slice {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    IsCompact (((fun v => A *ᵥ v) '' posOrthant d) ∩
      {v : Fin d → ℝ | v ∈ posOrthant d ∧ ∑ i, v i = 1}) := by
  let s : Fin d → ℝ := fun j => ∑ i, A i j
  have hs_nn : ∀ j, 0 ≤ s j := fun j => Finset.sum_nonneg fun i _ => hA i j
  have hsum_eq : ∀ u : Fin d → ℝ, ∑ i, (A *ᵥ u) i = ∑ j, s j * u j := fun u => by
    simp only [Matrix.mulVec, dotProduct, s, Finset.sum_mul]; exact Finset.sum_comm
  let U : Set (Fin d → ℝ) :=
    {u | (∀ j, 0 ≤ u j) ∧ (∀ j, s j = 0 → u j = 0) ∧ ∑ j, s j * u j = 1}
  have himg : (fun u => A *ᵥ u) '' U = ((fun v => A *ᵥ v) '' posOrthant d) ∩
      {v : Fin d → ℝ | v ∈ posOrthant d ∧ ∑ i, v i = 1} := by
    ext w; constructor
    · rintro ⟨u, ⟨hu_nn, _, hu_sum⟩, rfl⟩
      exact ⟨⟨u, mem_posOrthant.2 hu_nn, rfl⟩,
        mulVec_mem_posOrthant hA (mem_posOrthant.2 hu_nn), (hsum_eq u).trans hu_sum⟩
    · rintro ⟨⟨v, hv_nn, rfl⟩, _, hv_sum⟩
      let u : Fin d → ℝ := fun j => if s j = 0 then 0 else v j
      have hAv : A *ᵥ u = A *ᵥ v := funext fun i => by
        simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [u]; split_ifs with hsj
        · have hle := Finset.single_le_sum (fun i' _ => hA i' j) (Finset.mem_univ i)
          simp [show A i j = 0 by linarith [hA i j]]
        · rfl
      refine ⟨u, ⟨fun j => by
          dsimp [u]; split_ifs <;> [exact le_rfl; exact mem_posOrthant.1 hv_nn j],
        fun j hsj => by simp [u, hsj], (hsum_eq u).symm.trans (by rw [hAv, hv_sum])⟩, hAv⟩
  rw [← himg]
  have hU_closed : IsClosed U := by
    rw [show U = (⋂ j, {u : Fin d → ℝ | 0 ≤ u j}) ∩
        ((⋂ j, ⋂ _ : s j = 0, {u : Fin d → ℝ | u j = 0}) ∩
          {u : Fin d → ℝ | ∑ j, s j * u j = 1}) by ext u; simp [U]]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      ((isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply j) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  have hU_sub : U ⊆ Set.univ.pi fun j => Set.Icc 0 (if s j = 0 then 0 else (s j)⁻¹) :=
    fun u ⟨hu_nn, hu_zero, hu_sum⟩ j _ => ⟨hu_nn j, by
      split_ifs with hsj
      · simp [hu_zero j hsj]
      · rw [← one_div]
        exact (le_div_iff₀' (lt_of_le_of_ne (hs_nn j) (Ne.symm hsj))).2 (hu_sum ▸
          Finset.single_le_sum (fun k _ => mul_nonneg (hs_nn k) (hu_nn k)) (Finset.mem_univ j))⟩
  exact ((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hU_closed hU_sub).image
    (continuous_pi fun i => by simp only [Matrix.mulVec, dotProduct]; fun_prop)
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  fun i => by fin_cases i <;> assumption
private lemma swap_inv_ne {a b c : Fin 3} (h1 : c ≠ a := by decide) (h2 : c ≠ b := by decide) :
    (Equiv.swap a b)⁻¹ c = c := by rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne h1 h2]
private lemma permMatrix_apply_int {n : Type*} [DecidableEq n] (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix ℤ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
private lemma permMatrix_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (B : Matrix n n ℤ) (i j : n) : (σ.permMatrix ℤ * B) i j = B (σ i) j := by
  simp [Matrix.mul_apply]
private lemma mul_permMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (σ : Equiv.Perm n) (i j : n) : (A * σ.permMatrix ℤ) i j = A i (σ⁻¹ j) := by
  rw [← Matrix.transpose_apply (A * σ.permMatrix ℤ), Matrix.transpose_mul,
    Matrix.transpose_permMatrix, permMatrix_mul_apply, Matrix.transpose_apply]
private lemma isPermMatrix_of_row_sum_one (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hnn : ∀ i j, 0 ≤ A i j) (hdet : A.det ≠ 0) (hsum : ∀ i, A i 0 + A i 1 + A i 2 = 1) :
    ∃ σ : Equiv.Perm (Fin 3), A = σ.permMatrix ℤ := by
  have hex : ∀ i : Fin 3, ∃ j : Fin 3, A i j = 1 ∧ ∀ k, k ≠ j → A i k = 0 := fun i => by
    have h0 := hnn i 0; have h1 := hnn i 1; have h2 := hnn i 2; have hs := hsum i
    by_cases ha : A i 0 = 1
    · exact ⟨0, ha, forall_fin3 (fun h => (h rfl).elim) (fun _ => by omega) (fun _ => by omega)⟩
    · by_cases hb : A i 1 = 1
      · exact ⟨1, hb, forall_fin3 (fun _ => by omega) (fun h => (h rfl).elim) (fun _ => by omega)⟩
      · exact ⟨2, by omega, forall_fin3 (fun _ => by omega) (fun _ => by omega)
          (fun h => (h rfl).elim)⟩
  choose f hf1 hf0 using hex
  have hinj : Function.Injective f := fun i₁ i₂ heq => by
    by_contra hne
    refine hdet (Matrix.det_zero_of_row_eq hne (funext fun j => ?_))
    by_cases hj : j = f i₁
    · subst hj; rw [hf1 i₁, heq, hf1 i₂]
    · rw [hf0 i₁ j hj, hf0 i₂ j (by simpa [heq] using hj)]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), Matrix.ext fun i j => ?_⟩
  rw [permMatrix_apply_int]; change A i j = if f i = j then 1 else 0
  split_ifs with h
  · rw [← h, hf1 i]
  · exact hf0 i j (Ne.symm h)
private lemma sl3_perm_conj {n : ℕ} {A B : Matrix (Fin 3) (Fin 3) ℤ} (τ : Equiv.Perm (Fin 3))
    (hA_nn : ∀ i j, 0 ≤ A i j) (hB_nn : ∀ i j, 0 ≤ B i j)
    (hAdet : |A.det| = 1) (hBdet : |B.det| = 1) (hAB : A * B = sl3UndecompMatrix n) :
    (∀ i j, 0 ≤ (A * τ.permMatrix ℤ) i j) ∧ (∀ i j, 0 ≤ (τ⁻¹.permMatrix ℤ * B) i j) ∧
    |(A * τ.permMatrix ℤ).det| = 1 ∧ |(τ⁻¹.permMatrix ℤ * B).det| = 1 ∧
    (A * τ.permMatrix ℤ) * (τ⁻¹.permMatrix ℤ * B) = sl3UndecompMatrix n := by
  refine ⟨fun i j => by rw [mul_permMatrix_apply]; exact hA_nn i (τ⁻¹ j),
    fun i j => by rw [permMatrix_mul_apply]; exact hB_nn (τ⁻¹ i) j, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_permutation, abs_mul, hAdet, one_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  · rw [Matrix.det_mul, Matrix.det_permutation, abs_mul, hBdet, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ⁻¹) with h | h <;> simp [h]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (τ.permMatrix ℤ), ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one, Matrix.one_mul, hAB]
private lemma sl3_mul_entry {n : ℕ} {A B : Matrix (Fin 3) (Fin 3) ℤ}
    (hAB : A * B = sl3UndecompMatrix n) (i j : Fin 3) :
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j =
      !![1, 0, (n : ℤ); 1, (n : ℤ) - 1, 0; 1, 1, (n : ℤ) - 1] i j := by
  simpa [Matrix.mul_apply, Fin.sum_univ_three, sl3UndecompMatrix_def] using
    congr_fun (congr_fun hAB i) j
private lemma sl3_case_100 {n : ℕ} (hn : 3 ≤ n) (A B : Matrix (Fin 3) (Fin 3) ℤ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hB_nn : ∀ i j, 0 ≤ B i j)
    (hBdet : |B.det| = 1) (hAB : A * B = sl3UndecompMatrix n)
    (hB00 : B 0 0 = 1) (hB10 : B 1 0 = 0) (hB20 : B 2 0 = 0) :
    ∃ σ : Equiv.Perm (Fin 3), B = σ.permMatrix ℤ := by
  have heq := sl3_mul_entry hAB; have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have hA00 : A 0 0 = 1 := by have := heq 0 0; simp [hB00, hB10, hB20] at this; omega
  have hA10 : A 1 0 = 1 := by have := heq 1 0; simp [hB00, hB10, hB20] at this; omega
  have hM01 : B 0 1 + A 0 1 * B 1 1 + A 0 2 * B 2 1 = 0 := by simpa [hA00] using heq 0 1
  have hM02 : B 0 2 + A 0 1 * B 1 2 + A 0 2 * B 2 2 = n := by simpa [hA00] using heq 0 2
  have hM11 : B 0 1 + A 1 1 * B 1 1 + A 1 2 * B 2 1 = (n : ℤ) - 1 := by simpa [hA10] using heq 1 1
  have hM12 : B 0 2 + A 1 1 * B 1 2 + A 1 2 * B 2 2 = 0 := by simpa [hA10] using heq 1 2
  have hB01 : B 0 1 = 0 := by
    nlinarith only [hM01, hB_nn 0 1, hA_nn 0 1, hB_nn 1 1, hA_nn 0 2, hB_nn 2 1]
  have hB02 : B 0 2 = 0 := by
    nlinarith only [hM12, hB_nn 0 2, hA_nn 1 1, hB_nn 1 2, hA_nn 1 2, hB_nn 2 2]
  have hdetB : |B 1 1 * B 2 2 - B 1 2 * B 2 1| = 1 := by
    rw [Matrix.det_fin_three, hB00, hB01, hB02, hB10, hB20] at hBdet; simpa using hBdet
  rw [hB01, zero_add] at hM01 hM11; rw [hB02, zero_add] at hM02 hM12
  have hcases : (B 1 1 = 1 ∧ B 1 2 = 0 ∧ B 2 1 = 0 ∧ B 2 2 = 1) ∨
      (B 1 1 = 0 ∧ B 1 2 = 1 ∧ B 2 1 = 1 ∧ B 2 2 = 0) := by
    by_cases hA02 : A 0 2 = 0
    · rw [hA02, zero_mul, add_zero] at hM01 hM02
      have hA01_pos : 0 < A 0 1 := by nlinarith only [hM02, hn3, hA_nn 0 1, hB_nn 1 2]
      have hB11 : B 1 1 = 0 := by nlinarith only [hM01, hA01_pos, hB_nn 1 1]
      rw [hB11, zero_mul, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (hB_nn 1 2) (hB_nn 2 1))]
        at hdetB
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdetB with ⟨hB12, hB21⟩ | ⟨hB12, _⟩
      · rw [hB11, hB21, mul_zero, zero_add, mul_one] at hM11; rw [hB12, mul_one] at hM12
        have hA11 : A 1 1 = 0 := by nlinarith only [hM12, hA_nn 1 1, hA_nn 1 2, hB_nn 2 2]
        rw [hA11, zero_add, hM11] at hM12
        exact Or.inr ⟨hB11, hB12, hB21, by nlinarith only [hM12, hn3, hB_nn 2 2]⟩
      · linarith [hB_nn 1 2]
    · have hA02_pos : 0 < A 0 2 := lt_of_le_of_ne (hA_nn 0 2) (Ne.symm hA02)
      have hB21 : B 2 1 = 0 := by nlinarith only [hM01, hA02_pos, hA_nn 0 1, hB_nn 1 1, hB_nn 2 1]
      rw [hB21, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg (hB_nn 1 1) (hB_nn 2 2))] at hdetB
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hdetB with ⟨hB11, hB22⟩ | ⟨hB11, _⟩
      · rw [hB11, hB21, mul_zero, add_zero, mul_one] at hM11; rw [hB22, mul_one] at hM12
        have hA12 : A 1 2 = 0 := by nlinarith only [hM12, hA_nn 1 1, hB_nn 1 2, hA_nn 1 2]
        rw [hA12, add_zero, hM11] at hM12
        exact Or.inl ⟨hB11, by nlinarith only [hM12, hn3, hB_nn 1 2], hB21, hB22⟩
      · linarith [hB_nn 1 1]
  refine isPermMatrix_of_row_sum_one B hB_nn (by intro h; simp [h] at hBdet) ?_
  rcases hcases with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    exact forall_fin3 (by omega) (by omega) (by omega)
private lemma sl3_case_110_false {n : ℕ} (hn : 3 ≤ n) (A B : Matrix (Fin 3) (Fin 3) ℤ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hB_nn : ∀ i j, 0 ≤ B i j) (hAB : A * B = sl3UndecompMatrix n)
    (hB00 : B 0 0 = 1) (hB10 : B 1 0 = 1) (hB20 : B 2 0 = 0)
    (hA00 : A 0 0 = 1) (hA01 : A 0 1 = 0) : False := by
  have heq := sl3_mul_entry hAB; have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have h10 : A 1 0 + A 1 1 = 1 := by have := heq 1 0; simp [hB00, hB10, hB20] at this; linarith
  have h20 : A 2 0 + A 2 1 = 1 := by have := heq 2 0; simp [hB00, hB10, hB20] at this; linarith
  have hM01 : B 0 1 + A 0 2 * B 2 1 = 0 := by simpa [hA00, hA01] using heq 0 1
  have hM02 : B 0 2 + A 0 2 * B 2 2 = n := by simpa [hA00, hA01] using heq 0 2
  have hM11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 + A 1 2 * B 2 1 = (n : ℤ) - 1 := by simpa using heq 1 1
  have hM12 : A 1 0 * B 0 2 + A 1 1 * B 1 2 + A 1 2 * B 2 2 = 0 := by simpa using heq 1 2
  have hM21 : A 2 0 * B 0 1 + A 2 1 * B 1 1 + A 2 2 * B 2 1 = 1 := by simpa using heq 2 1
  have hM22 : A 2 0 * B 0 2 + A 2 1 * B 1 2 + A 2 2 * B 2 2 = (n : ℤ) - 1 := by simpa using heq 2 2
  have hB01 : B 0 1 = 0 := by nlinarith only [hM01, hB_nn 0 1, hA_nn 0 2, hB_nn 2 1]
  rcases (show (A 1 0 = 1 ∧ A 1 1 = 0) ∨ (A 1 0 = 0 ∧ A 1 1 = 1) by
      have := hA_nn 1 0; have := hA_nn 1 1; omega) with ⟨hA10, hA11⟩ | ⟨hA10, hA11⟩
  · rw [hA10, hA11, hB01] at hM11; rw [hA10, hA11] at hM12
    have hB02 : B 0 2 = 0 := by nlinarith only [hM12, hB_nn 0 2, hA_nn 1 2, hB_nn 2 2]
    have hA02_pos : 0 < A 0 2 := by nlinarith only [hM02, hB02, hn3, hA_nn 0 2, hB_nn 2 2]
    have hB21 : B 2 1 = 0 := by nlinarith only [hM01, hB01, hA02_pos, hB_nn 2 1]
    rw [hB21] at hM11; linarith only [hM11, hn3]
  · rw [hA10, hA11] at hM11 hM12
    have hB12 : B 1 2 = 0 := by nlinarith only [hM12, hB_nn 1 2, hA_nn 1 2, hB_nn 2 2]
    rcases (show (A 2 0 = 1 ∧ A 2 1 = 0) ∨ (A 2 0 = 0 ∧ A 2 1 = 1) by
        have := hA_nn 2 0; have := hA_nn 2 1; omega) with ⟨hA20, hA21⟩ | ⟨hA20, hA21⟩
    · rw [hA20, hA21, hB01] at hM21; rw [hA20, hA21] at hM22
      have hmul : A 2 2 * B 2 1 = 1 := by linarith only [hM21]
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hmul with ⟨_, hB21⟩ | ⟨_, hB21⟩
      · rw [hB01, hB21] at hM01; have hA02 : A 0 2 = 0 := by linarith only [hM01]
        rw [hA02] at hM02; nlinarith only [hM02, hM22, hA_nn 2 2, hB_nn 2 2]
      · linarith [hB_nn 2 1]
    · rw [hA20, hA21] at hM21 hM22
      have hB22_pos : 0 < B 2 2 := by nlinarith only [hM22, hB12, hn3, hA_nn 2 2, hB_nn 2 2]
      have hA12 : A 1 2 = 0 := by nlinarith only [hM12, hB12, hB22_pos, hA_nn 1 2]
      rw [hA12] at hM11; nlinarith only [hM11, hM21, hn3, hA_nn 2 2, hB_nn 2 1]
private lemma sl3_undecomp_abs {n : ℕ} (hn : 3 ≤ n) (A B : Matrix (Fin 3) (Fin 3) ℤ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hB_nn : ∀ i j, 0 ≤ B i j)
    (hAdet : |A.det| = 1) (hBdet : |B.det| = 1) (hAB : A * B = sl3UndecompMatrix n) :
    (∃ σ : Equiv.Perm (Fin 3), A = σ.permMatrix ℤ) ∨
      (∃ σ : Equiv.Perm (Fin 3), B = σ.permMatrix ℤ) := by
  have hAdet_ne : A.det ≠ 0 := fun h => by simp [h] at hAdet
  have hBdet_ne : B.det ≠ 0 := fun h => by simp [h] at hBdet
  have hB0_le1 : ∀ k : Fin 3, B k 0 = 0 ∨ B k 0 = 1 := fun k => by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, A i k ≠ 0 := by
      by_contra h; push Not at h; exact hAdet_ne (Matrix.det_eq_zero_of_column_eq_zero k h)
    have hmul : (A * B) i 0 = 1 := by rw [hAB]; fin_cases i <;> simp [sl3UndecompMatrix_def]
    have hle : A i k * B k 0 ≤ 1 := by
      rw [← hmul, Matrix.mul_apply]
      exact Finset.single_le_sum (fun r _ => mul_nonneg (hA_nn i r) (hB_nn r 0)) (Finset.mem_univ k)
    have hAi := hA_nn i k; have hBk := hB_nn k 0
    have hle1 : B k 0 ≤ 1 := by nlinarith only [hle, hAi, hBk, (show 1 ≤ A i k by omega)]
    omega
  have hB0_nz : B 0 0 + B 1 0 + B 2 0 ≠ 0 := fun h0 =>
    have := hB_nn 0 0; have := hB_nn 1 0; have := hB_nn 2 0
    hBdet_ne (Matrix.det_eq_zero_of_column_eq_zero 0 (forall_fin3 (by omega) (by omega) (by omega)))
  have h110 : ∀ (A' B' : Matrix (Fin 3) (Fin 3) ℤ), (∀ i j, 0 ≤ A' i j) → (∀ i j, 0 ≤ B' i j) →
      |A'.det| = 1 → |B'.det| = 1 → A' * B' = sl3UndecompMatrix n →
      B' 0 0 = 1 → B' 1 0 = 1 → B' 2 0 = 0 → False := fun A' B' hAn hBn hAd hBd hM h0 h1 h2 => by
    have hsum0 : A' 0 0 + A' 0 1 = 1 := by
      have h := sl3_mul_entry hM 0 0; simp [h0, h1, h2] at h; linarith
    rcases (show (A' 0 0 = 1 ∧ A' 0 1 = 0) ∨ (A' 0 0 = 0 ∧ A' 0 1 = 1) by
        have := hAn 0 0; have := hAn 0 1; omega) with ⟨h00, h01⟩ | ⟨h00, h01⟩
    · exact sl3_case_110_false hn A' B' hAn hBn hM h0 h1 h2 h00 h01
    · obtain ⟨h1', h2', _, _, h5'⟩ := sl3_perm_conj (Equiv.swap (0 : Fin 3) 1) hAn hBn hAd hBd hM
      exact sl3_case_110_false hn _ _ h1' h2' h5' (by rw [permMatrix_mul_apply]; exact h1)
        (by rw [permMatrix_mul_apply]; exact h0)
        (by rw [permMatrix_mul_apply, swap_inv_ne]; exact h2)
        (by rw [mul_permMatrix_apply]; exact h01) (by rw [mul_permMatrix_apply]; exact h00)
  have hswap100 : ∀ τ : Equiv.Perm (Fin 3), B (τ⁻¹ 0) 0 = 1 → B (τ⁻¹ 1) 0 = 0 → B (τ⁻¹ 2) 0 = 0 →
      ∃ σ : Equiv.Perm (Fin 3), B = σ.permMatrix ℤ := fun τ e0 e1 e2 => by
    obtain ⟨h1', h2', _, h4', h5'⟩ := sl3_perm_conj τ hA_nn hB_nn hAdet hBdet hAB
    obtain ⟨σ, hσ⟩ := sl3_case_100 hn _ _ h1' h2' h4' h5'
      (by rw [permMatrix_mul_apply]; exact e0) (by rw [permMatrix_mul_apply]; exact e1)
      (by rw [permMatrix_mul_apply]; exact e2)
    exact ⟨σ * τ, by rw [Matrix.permMatrix_mul, ← hσ, ← Matrix.mul_assoc, ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one, Matrix.one_mul]⟩
  have hswap110 : ∀ τ : Equiv.Perm (Fin 3), B (τ⁻¹ 0) 0 = 1 → B (τ⁻¹ 1) 0 = 1 → B (τ⁻¹ 2) 0 = 0 →
      False := fun τ e0 e1 e2 => by
    obtain ⟨h1', h2', h3', h4', h5'⟩ := sl3_perm_conj τ hA_nn hB_nn hAdet hBdet hAB
    exact h110 _ _ h1' h2' h3' h4' h5' (by rw [permMatrix_mul_apply]; exact e0)
      (by rw [permMatrix_mul_apply]; exact e1) (by rw [permMatrix_mul_apply]; exact e2)
  rcases hB0_le1 0 with h0 | h0 <;> rcases hB0_le1 1 with h1 | h1 <;> rcases hB0_le1 2 with h2 | h2
  · omega
  · exact Or.inr (hswap100 (Equiv.swap 0 2) h2 (by rw [swap_inv_ne]; exact h1) h0)
  · exact Or.inr (hswap100 (Equiv.swap 0 1) h1 h0 (by rw [swap_inv_ne]; exact h2))
  · exact (hswap110 (Equiv.swap 0 2) h2 (by rw [swap_inv_ne]; exact h1) h0).elim
  · exact Or.inr (sl3_case_100 hn A B hA_nn hB_nn hBdet hAB h0 h1 h2)
  · exact (hswap110 (Equiv.swap 1 2) (by rw [swap_inv_ne]; exact h0) h2 h1).elim
  · exact (h110 A B hA_nn hB_nn hAdet hBdet hAB h0 h1 h2).elim
  · exact Or.inl (isPermMatrix_of_row_sum_one A hA_nn hAdet_ne fun i => by
      have hM : sl3UndecompMatrix n i 0 = 1 := by fin_cases i <;> simp [sl3UndecompMatrix_def]
      simpa [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2, hM] using
        congr_fun (congr_fun hAB i) 0)

/-! ### Public Theorems -/

public section

/-- The Gauss map matrix cocycle has determinant `-1` (and is therefore unimodular). -/
theorem det_gaussCocycle (α : ℝ) : (gaussCocycle α).det = -1 := by
  rw [gaussCocycle_def, Matrix.det_fin_two_of]; ring

/-- The projective matrix step identity for the Gauss map cocycle on `(0, ∞)`. -/
theorem gaussCocycle_step {α : ℝ} (h0 : 0 < α) :
    ![α, 1] = α • ((gaussCocycle α).map Int.cast *ᵥ ![GenContFract.gaussMap α, 1]) := by
  ext i; fin_cases i
  · simp [gaussCocycle_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      gaussCocycle_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Int.cast_one, one_mul, mul_one]
    rw [add_comm, GenContFract.gaussDigit_add_gaussMap]; exact (mul_inv_cancel₀ h0.ne').symm

/-- Dirichlet's simultaneous approximation theorem: for every `d ≥ 1`, `α ∈ ℝ^d`, and `Q ≥ 1`,
there exist `1 ≤ q ≤ Q^d` and `p ∈ ℤ^d` with `|q α_i - p_i| < 1 / Q` for all `i`. -/
theorem dirichlet_simultaneous {d : ℕ} (hd : 1 ≤ d) (α : Fin d → ℝ) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ (q : ℕ) (p : Fin d → ℤ),
      1 ≤ q ∧ (q : ℝ) ≤ Q ^ d ∧ ∀ i, |(q : ℝ) * α i - (p i : ℝ)| < 1 / Q := by
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ; have hQd_pos : 0 < Q ^ d := pow_pos hQ_pos d
  set M : ℕ := ⌊Q ^ d⌋₊; have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  set s : ℝ := Q ^ d / ((M : ℝ) + 1); have hs_pos : 0 < s := div_pos hQd_pos hM1_pos
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set c : ℝ := s ^ ((1 : ℝ) / ((d : ℝ) + 1)); have hc_pos : 0 < c := Real.rpow_pos_of_pos hs_pos _
  have hc_lt : c < 1 := Real.rpow_lt_one hs_pos.le
    ((div_lt_one hM1_pos).2 (Nat.lt_floor_add_one (Q ^ d))) (div_pos zero_lt_one hd1_pos)
  set P : ℝ := ((M : ℝ) + 1) * c; set δ : ℝ := (1 / Q) * c
  have hδ_lt_inv : δ < 1 / Q := mul_lt_of_lt_one_right (div_pos zero_lt_one hQ_pos) hc_lt
  have hvol : 1 ≤ P ^ Fintype.card (Fin 1) * δ ^ Fintype.card (Fin d) := by
    have hc_pow : c ^ (d + 1) = s := by
      rw [← Real.rpow_natCast c (d + 1), ← Real.rpow_mul hs_pos.le]
      push_cast; rw [div_mul_cancel₀ 1 hd1_pos.ne', Real.rpow_one]
    simp only [Fintype.card_fin, pow_one]
    exact le_of_eq (show (1 : ℝ) = P * δ ^ d by
      rw [show P * δ ^ d = ((M : ℝ) + 1) * (1 / Q ^ d) * s by
        rw [← hc_pow, ← one_div_pow]; dsimp [P, δ]; ring]
      dsimp [s]; field_simp [hQd_pos.ne', hM1_pos.ne'])
  obtain ⟨y, x, hy_ne, hy_le, hxy⟩ := Matrix.exists_int_abs_sum_mul_sub_le
    (Matrix.of fun (i : Fin d) (_ : Fin 1) => α i) (by positivity) (by positivity)
    (lt_of_lt_of_le hδ_lt_inv ((div_le_one hQ_pos).2 hQ)) hvol
  have hy0_ne : y 0 ≠ 0 := fun h0 => hy_ne (funext fun j => by fin_cases j; exact h0)
  set q : ℕ := (y 0).natAbs
  have habs : (q : ℝ) = |(y 0 : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hq_lt : (q : ℝ) < (M : ℝ) + 1 :=
    habs ▸ lt_of_le_of_lt (hy_le 0) (mul_lt_of_lt_one_right hM1_pos hc_lt)
  have hq_le_Qd : (q : ℝ) ≤ Q ^ d := le_trans
    (by exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hq_lt : q < M + 1))
    (Nat.floor_le hQd_pos.le)
  have hxy' : ∀ i : Fin d, |α i * (y 0 : ℝ) - (x i : ℝ)| < 1 / Q := fun i =>
    lt_of_le_of_lt (by simpa [Fin.sum_univ_one] using hxy i) hδ_lt_inv
  rcases lt_or_gt_of_ne hy0_ne with hneg | hpos
  · refine ⟨q, fun i => -x i, Nat.succ_le_of_lt (Int.natAbs_pos.2 hy0_ne), hq_le_Qd, fun i => ?_⟩
    rw [habs, abs_of_neg (by exact_mod_cast hneg : (y 0 : ℝ) < 0),
      show -(y 0 : ℝ) * α i - ((-x i : ℤ) : ℝ) = -(α i * (y 0 : ℝ) - (x i : ℝ)) by
        push_cast; ring, abs_neg]; exact hxy' i
  · refine ⟨q, x, Nat.succ_le_of_lt (Int.natAbs_pos.2 hy0_ne), hq_le_Qd, fun i => ?_⟩
    rw [habs, abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < (y 0 : ℝ)), mul_comm]; exact hxy' i

/-- Infinitely many simultaneous rational approximations satisfying Dirichlet's exponent
`1 + 1 / d`. -/
theorem dirichlet_infinitely_many {d : ℕ} (hd : 1 ≤ d) (α : Fin d → ℝ) :
    {pq : (Fin d → ℤ) × ℕ |
      1 ≤ pq.2 ∧ ∀ i, |(pq.1 i : ℝ) / (pq.2 : ℝ) - α i| <
        1 / (pq.2 : ℝ) ^ (1 + 1 / (d : ℝ))}.Infinite := by
  by_cases hrat : ∃ (q₀ : ℕ) (p₀ : Fin d → ℤ), 1 ≤ q₀ ∧ ∀ i, (q₀ : ℝ) * α i = (p₀ i : ℝ)
  · obtain ⟨q₀, p₀, hq₀, hα⟩ := hrat
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => (fun i => ((k + 1 : ℕ) : ℤ) * p₀ i, (k + 1) * q₀)) (fun k₁ k₂ h => by
        have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₀) (congr_arg Prod.snd h); omega)
      fun k => ⟨Nat.mul_pos (Nat.succ_pos k) (by omega), fun i => ?_⟩
    have hq_rpos : (0 : ℝ) < (((k + 1) * q₀ : ℕ) : ℝ) := by positivity
    have hzero : (((((k + 1 : ℕ) : ℤ) * p₀ i : ℤ) : ℝ) / (((k + 1) * q₀ : ℕ) : ℝ) - α i) = 0 := by
      have hq₀_ne : (q₀ : ℝ) ≠ 0 := by positivity
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; rw [← hα i]; field_simp [hq₀_ne, hk_ne]; ring
    rw [hzero, abs_zero]; exact div_pos zero_lt_one (Real.rpow_pos_of_pos hq_rpos _)
  · push Not at hrat; by_contra hfin; rw [Set.not_infinite] at hfin
    let F : Finset ((Fin d → ℤ) × ℕ) := hfin.toFinset
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let M : (Fin d → ℤ) × ℕ → ℝ := fun pq =>
      Finset.univ.sup' Finset.univ_nonempty fun i => |(pq.2 : ℝ) * α i - (pq.1 i : ℝ)|
    have hM_pos : ∀ pq ∈ F, 0 < M pq := fun pq hpq => by
      obtain ⟨i₀, hi₀⟩ := hrat pq.2 pq.1 (hfin.mem_toFinset.1 hpq).1
      exact lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 hi₀))
        (Finset.le_sup' (fun i => |(pq.2 : ℝ) * α i - (pq.1 i : ℝ)|) (Finset.mem_univ i₀))
    let Q : ℝ := 1 + ∑ pq ∈ F, (M pq)⁻¹
    have hQ : 1 ≤ Q := by linarith [Finset.sum_nonneg fun pq hpq => inv_nonneg.2 (hM_pos pq hpq).le]
    have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
    obtain ⟨q, p, hq, hq_le, happrox⟩ := dirichlet_simultaneous hd α hQ
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by positivity
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hmemF : (p, q) ∈ F := hfin.mem_toFinset.2 ⟨hq, fun i => by
      have hdiv : |(p i : ℝ) / (q : ℝ) - α i| = |(q : ℝ) * α i - (p i : ℝ)| / (q : ℝ) := by
        rw [abs_sub_comm, show α i - (p i : ℝ) / (q : ℝ) = ((q : ℝ) * α i - (p i : ℝ)) / (q : ℝ) by
          field_simp [hq_rpos.ne'], abs_div, abs_of_pos hq_rpos]
      have hq_rpow : (q : ℝ) ^ (1 / (d : ℝ)) ≤ Q := le_trans
        (Real.rpow_le_rpow hq_rpos.le hq_le (div_nonneg zero_le_one hd_rpos.le))
        (le_of_eq (by rw [← Real.rpow_natCast Q d, ← Real.rpow_mul hQ_pos.le,
          mul_one_div_cancel hd_rpos.ne', Real.rpow_one]))
      rw [hdiv]
      calc |(q : ℝ) * α i - (p i : ℝ)| / (q : ℝ)
          < (1 / Q) / (q : ℝ) := div_lt_div_of_pos_right (happrox i) hq_rpos
        _ = 1 / ((q : ℝ) * Q) := by rw [div_div, mul_comm]
        _ ≤ 1 / ((q : ℝ) * (q : ℝ) ^ (1 / (d : ℝ))) :=
            one_div_le_one_div_of_le (mul_pos hq_rpos (Real.rpow_pos_of_pos hq_rpos _))
              (mul_le_mul_of_nonneg_left hq_rpow hq_rpos.le)
        _ = 1 / (q : ℝ) ^ (1 + 1 / (d : ℝ)) := by rw [Real.rpow_add hq_rpos, Real.rpow_one]⟩
    have hM_lt : M (p, q) < 1 / Q := (Finset.sup'_lt_iff _).2 fun i _ => happrox i
    have hlt_M : 1 / Q < M (p, q) := by
      rw [one_div, inv_lt_comm₀ hQ_pos (hM_pos (p, q) hmemF)]
      have := Finset.single_le_sum (fun pq hpq => inv_nonneg.2 (hM_pos pq hpq).le) hmemF
      dsimp [Q]; linarith
    linarith

/-- The `(d + 1) × (d + 1)` approximation lattice generator matrix has determinant `t`. -/
theorem det_approxLatticeMatrix {d : ℕ} (α : Fin d → ℝ) (t : ℝ) :
    (approxLatticeMatrix α t).det = t := by
  have htri : (approxLatticeMatrix α t).BlockTriangular id := fun i j hij => by
    change j < i at hij; have hj : j.1 < d := lt_of_lt_of_le hij (Nat.le_of_lt_succ i.isLt)
    rw [approxLatticeMatrix_def]; simp only [Matrix.of_apply, hj, ↓reduceIte, ne_of_gt hij]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]; simp

/-- The homogeneous diagonal flow `g_t = diag(e^t I_d, e^{-dt})` is unimodular. -/
theorem det_diagonalFlow (d : ℕ) (t : ℝ) : (diagonalFlow d t).det = 1 := by
  rw [diagonalFlow_def, Matrix.det_diagonal, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_nat_mul, ← Real.exp_add, show (d : ℝ) * t + -(d : ℝ) * t = 0 by ring,
    Real.exp_zero]

/-- An LLL-short vector in the lattice `Λ_t` yields simultaneous rational approximations with
explicit denominator and error bounds. -/
theorem lll_short_vector_approx {d : ℕ} (hd : 1 ≤ d) (α : Fin d → ℝ) {t : ℝ} (ht : 0 < t)
    (p : Fin d → ℤ) {q : ℕ} (hq : 1 ≤ q)
    (hb : ‖WithLp.toLp 2
      (approxLatticeMatrix α t *ᵥ Fin.snoc (fun i => (p i : ℝ)) (q : ℝ))‖ ≤
        (2 : ℝ) ^ ((d : ℝ) / 4) * t ^ (1 / ((d : ℝ) + 1))) :
    (∀ i, |(p i : ℝ) - α i * (q : ℝ)| ≤
      (2 : ℝ) ^ (((d : ℝ) + 1) / 4) / (q : ℝ) ^ (1 / (d : ℝ))) ∧
    (q : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 4) * (t ^ (-(1 / ((d : ℝ) + 1)))) ^ d := by
  set v : Fin (d + 1) → ℝ := approxLatticeMatrix α t *ᵥ Fin.snoc (fun i => (p i : ℝ)) (q : ℝ)
  set B : ℝ := (2 : ℝ) ^ ((d : ℝ) / 4) * t ^ (1 / ((d : ℝ) + 1))
  have hv_cast : ∀ i : Fin d, v i.castSucc = (p i : ℝ) - α i * (q : ℝ) := fun i => by
    simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      approxLatticeMatrix_castSucc_castSucc, approxLatticeMatrix_castSucc_last,
      Fin.snoc_castSucc, Fin.snoc_last, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; ring
  have hv_le : ∀ k : Fin (d + 1), |v k| ≤ B := fun k =>
    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 v) k) hb
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hq_bound : (q : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 4) * (t ^ (-(1 / ((d : ℝ) + 1)))) ^ d := by
    have hv_last : v (Fin.last d) = t * (q : ℝ) := by
      simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
        approxLatticeMatrix_last_castSucc, approxLatticeMatrix_last_last,
        Fin.snoc_castSucc, Fin.snoc_last, zero_mul, Finset.sum_const_zero, zero_add]
    have htq : t * (q : ℝ) ≤ B := by
      have := hv_le (Fin.last d); rwa [hv_last, abs_of_pos (mul_pos ht hq_pos)] at this
    refine le_trans ((le_div_iff₀' ht).2 htq) (le_of_eq ?_)
    rw [show B / t = (2 : ℝ) ^ ((d : ℝ) / 4) * (t ^ (1 / ((d : ℝ) + 1)) / t) by dsimp [B]; ring]
    congr 1; rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul ht.le]; congr 1; field_simp [hd1_pos.ne']; ring
  refine ⟨fun i => (le_div_iff₀ (Real.rpow_pos_of_pos hq_pos _)).2 ?_, hq_bound⟩
  have hq_rpow : (q : ℝ) ^ (1 / (d : ℝ)) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 4) * t ^ (-(1 / ((d : ℝ) + 1))) := le_trans
    (Real.rpow_le_rpow hq_pos.le hq_bound (div_nonneg zero_le_one hd_pos.le))
    (le_of_eq (by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast _ d,
        ← Real.rpow_mul (Real.rpow_nonneg ht.le _), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      congr 2; field_simp [hd_pos.ne']))
  refine le_trans (mul_le_mul (hv_cast i ▸ hv_le i.castSucc) hq_rpow
    (Real.rpow_nonneg hq_pos.le _) (by positivity)) (le_of_eq ?_)
  rw [show B * ((2 : ℝ) ^ ((1 : ℝ) / 4) * t ^ (-(1 / ((d : ℝ) + 1)))) =
      ((2 : ℝ) ^ ((d : ℝ) / 4) * (2 : ℝ) ^ ((1 : ℝ) / 4)) *
        (t ^ (1 / ((d : ℝ) + 1)) * t ^ (-(1 / ((d : ℝ) + 1)))) by dsimp [B]; ring,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add ht,
    add_neg_cancel, Real.rpow_zero, mul_one]; congr 1; ring

/-- Furstenberg's nested cones theorem: if a sequence of nonnegative `d × d` matrices with
nonzero initial products contains infinitely many disjoint blocks whose product equals a fixed
strictly positive matrix `B`, then the intersection of the nested cone images `M_0 ⋯ M_{n-1} ℝ₊^d`
is a single ray `ℝ₊ · l` generated by a nonzero vector `l ∈ ℝ₊^d`. -/
theorem furstenberg_nested_cones {d : ℕ} (hd : 1 ≤ d)
    (M : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hM_nonneg : ∀ n i j, 0 ≤ M n i j) (hM_prod_ne : ∀ n, matSeqProd M n ≠ 0)
    (B : Matrix (Fin d) (Fin d) ℝ) (hB_pos : ∀ i j, 0 < B i j)
    (j k : ℕ → ℕ) (hjk : ∀ m, j m < k m) (hkj : ∀ m, k m ≤ j (m + 1))
    (hB_eq : ∀ m, matRangeProd M (j m) (k m) = B) :
    ∃ l ∈ posOrthant d, l ≠ 0 ∧
      (⋂ n : ℕ, (fun v => matSeqProd M n *ᵥ v) '' posOrthant d) =
        (fun c : ℝ => c • l) '' Set.Ici (0 : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let K : ℕ → Set (Fin d → ℝ) := fun n =>
    ((fun v => matSeqProd M n *ᵥ v) '' posOrthant d) ∩ {v | v ∈ posOrthant d ∧ ∑ i, v i = 1}
  have hK_ne : ∀ n, (K n).Nonempty := fun n => by
    obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j : Fin d, matSeqProd M n i j ≠ 0 := by
      by_contra h; push Not at h; exact hM_prod_ne n (Matrix.ext h)
    have hnn := matSeqProd_nonneg M hM_nonneg n; let e : Fin d → ℝ := Pi.single j₀ 1
    have he : e ∈ posOrthant d := mem_posOrthant.2 fun r => by
      dsimp [e]; by_cases hr : r = j₀ <;> simp [hr]
    let w : Fin d → ℝ := matSeqProd M n *ᵥ e
    have hw : w ∈ posOrthant d := mulVec_mem_posOrthant hnn he
    have hS_pos : 0 < ∑ i, w i := lt_of_lt_of_le
      (show 0 < w i₀ by simpa [w, e] using lt_of_le_of_ne (hnn i₀ j₀) (Ne.symm hij₀))
      (Finset.single_le_sum (fun i _ => mem_posOrthant.1 hw i) (Finset.mem_univ i₀))
    refine ⟨(∑ i, w i)⁻¹ • w, ⟨(∑ i, w i)⁻¹ • e, mem_posOrthant.2 fun r =>
      mul_nonneg (inv_nonneg.2 hS_pos.le) (mem_posOrthant.1 he r), by
        dsimp only [w]; rw [Matrix.mulVec_smul]⟩,
      mem_posOrthant.2 fun r => mul_nonneg (inv_nonneg.2 hS_pos.le) (mem_posOrthant.1 hw r), by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hS_pos.ne'⟩
  obtain ⟨l, hlK⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n x ⟨⟨v, hv, hx⟩, hxΔ⟩ => ⟨⟨M n *ᵥ v, mulVec_mem_posOrthant (hM_nonneg n) hv, by
      dsimp only at hx ⊢; rw [← hx, matSeqProd_succ, Matrix.mulVec_mulVec]⟩, hxΔ⟩)
    hK_ne (isCompact_cone_slice (matSeqProd_nonneg M hM_nonneg 0))
    (fun n => (isCompact_cone_slice (matSeqProd_nonneg M hM_nonneg n)).isClosed)
  have hl_inter : l ∈ ⋂ n : ℕ, (fun v => matSeqProd M n *ᵥ v) '' posOrthant d :=
    Set.mem_iInter.2 fun n => (Set.mem_iInter.1 hlK n).1
  have hl_pos : l ∈ posOrthant d := (Set.mem_iInter.1 hlK 0).2.1
  have hl_ne : l ≠ 0 := fun h0 => by have := (Set.mem_iInter.1 hlK 0).2.2; simp [h0] at this
  let mB : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin d × Fin d => B p.1 p.2
  let MB : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin d × Fin d => B p.1 p.2
  have hmB_pos : 0 < mB := (Finset.lt_inf'_iff _).2 fun p _ => hB_pos p.1 p.2
  have hB_bounds : ∀ i j, mB ≤ B i j ∧ B i j ≤ MB := fun i j =>
    ⟨Finset.inf'_le (fun p : Fin d × Fin d => B p.1 p.2) (Finset.mem_univ (i, j)),
     Finset.le_sup' (fun p : Fin d × Fin d => B p.1 p.2) (Finset.mem_univ (i, j))⟩
  have hmMB : mB ≤ MB := le_trans (hB_bounds ⟨0, hd⟩ ⟨0, hd⟩).1 (hB_bounds ⟨0, hd⟩ ⟨0, hd⟩).2
  let c : ℝ := mB / MB
  have hc_pos : 0 < c := div_pos hmB_pos (lt_of_lt_of_le hmB_pos hmMB)
  have hc_le : c ≤ 1 := (div_le_one (lt_of_lt_of_le hmB_pos hmMB)).2 hmMB
  have hkm_mono : ∀ a b : ℕ, a ≤ b → k a ≤ k b := fun a b hab => by
    induction hab with
    | refl => exact le_rfl
    | @step b _ ih => exact le_trans ih (le_trans (hkj b) (le_of_lt (hjk (b + 1))))
  have huniq : ∀ x ∈ ⋂ n : ℕ, (fun v => matSeqProd M n *ᵥ v) '' posOrthant d,
      x ≠ 0 → ∃ lam : ℝ, 0 ≤ lam ∧ x = lam • l := fun x hx hx_ne => by
    have hbounds : ∀ m : ℕ, ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧
        β / α - 1 ≤ (1 - c) ^ m * (c⁻¹ ^ 2 - 1) ∧ ∀ i, α * l i ≤ x i ∧ x i ≤ β * l i := fun m => by
      obtain ⟨u, hu, hxu⟩ := Set.mem_iInter.1 hx (k m)
      obtain ⟨v, hv, hlv⟩ := Set.mem_iInter.1 hl_inter (k m); dsimp only at hxu hlv
      have hu_ne : u ≠ 0 := fun h => hx_ne (by rw [← hxu, h, Matrix.mulVec_zero])
      have hv_ne : v ≠ 0 := fun h => hl_ne (by rw [← hlv, h, Matrix.mulVec_zero])
      have hind : ∀ t : ℕ, t ≤ m →
          ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ β / α - 1 ≤ (1 - c) ^ t * (c⁻¹ ^ 2 - 1) ∧
            ∀ i, α * (matRangeProd M (j (m - t)) (k m) *ᵥ v) i ≤
              (matRangeProd M (j (m - t)) (k m) *ᵥ u) i ∧
              (matRangeProd M (j (m - t)) (k m) *ᵥ u) i ≤
                β * (matRangeProd M (j (m - t)) (k m) *ᵥ v) i := fun t => by
        induction t with
        | zero =>
          intro _; simp only [Nat.sub_zero, pow_zero, one_mul, hB_eq m]
          obtain ⟨α, β, hα, hαβ, hrat, hbi⟩ :=
            birkhoff_base hmB_pos hmMB hB_bounds hu hv hu_ne hv_ne
          exact ⟨α, β, hα, hαβ, hrat.le, hbi⟩
        | succ t ih =>
          intro ht; obtain ⟨α, β, hα, hαβ, hrat, hbi⟩ := ih (Nat.le_of_succ_le ht)
          let r : ℕ := m - (t + 1); have hr1 : r + 1 = m - t := by omega
          have hjr1_km : j (r + 1) ≤ k m :=
            le_trans (le_of_lt (hjk (r + 1))) (hkm_mono (r + 1) m (by omega))
          have hsplit : matRangeProd M (j r) (k m) =
              B * (matRangeProd M (k r) (j (r + 1)) * matRangeProd M (j (r + 1)) (k m)) := by
            rw [matRangeProd_split M (le_of_lt (hjk r)) (le_trans (hkj r) hjr1_km), hB_eq r,
              matRangeProd_split M (hkj r) hjr1_km]
          let w₂ := matRangeProd M (k r) (j (r + 1)) *ᵥ (matRangeProd M (j (r + 1)) (k m) *ᵥ v)
          have hw₂_ne : w₂ ≠ 0 := fun hw0 => by
            have hprod : matSeqProd M (k m) *ᵥ v = matSeqProd M (k r) *ᵥ w₂ := by
              rw [matSeqProd_split M (hkm_mono r m (by omega)),
                matRangeProd_split M (hkj r) hjr1_km, ← Matrix.mulVec_mulVec,
                ← Matrix.mulVec_mulVec]
            rw [hw0, Matrix.mulVec_zero] at hprod; exact hl_ne (hlv.symm.trans hprod)
          obtain ⟨α', β', hα', hα'β', hrat', hbi'⟩ := birkhoff_contract hmB_pos hmMB hB_bounds
            (mulVec_mem_posOrthant (matRangeProd_nonneg M hM_nonneg _ _)
              (mulVec_mem_posOrthant (matRangeProd_nonneg M hM_nonneg _ _) hv)) hw₂_ne hα hαβ
            (mulVec_ratio_preserve (matRangeProd_nonneg M hM_nonneg _ _) (by simpa [hr1] using hbi))
          refine ⟨α', β', hα', hα'β', le_trans hrat' (le_trans
            (mul_le_mul_of_nonneg_left hrat (sub_nonneg.2 hc_le))
            (le_of_eq (by rw [pow_succ']; ring))), fun i => ?_⟩
          change α' * (matRangeProd M (j r) (k m) *ᵥ v) i ≤ (matRangeProd M (j r) (k m) *ᵥ u) i ∧
            (matRangeProd M (j r) (k m) *ᵥ u) i ≤ β' * (matRangeProd M (j r) (k m) *ᵥ v) i
          simpa [hsplit, w₂, hr1] using hbi' i
      obtain ⟨α, β, hα, hαβ, hrat, hbi⟩ := hind m le_rfl; rw [Nat.sub_self] at hbi
      have hj0_km : j 0 ≤ k m := le_trans (le_of_lt (hjk 0)) (hkm_mono 0 m (Nat.zero_le m))
      refine ⟨α, β, hα, hαβ, hrat, fun i => ?_⟩
      rw [show x = matSeqProd M (j 0) *ᵥ (matRangeProd M (j 0) (k m) *ᵥ u) by
            rw [Matrix.mulVec_mulVec, ← matSeqProd_split M hj0_km, hxu],
          show l = matSeqProd M (j 0) *ᵥ (matRangeProd M (j 0) (k m) *ᵥ v) by
            rw [Matrix.mulVec_mulVec, ← matSeqProd_split M hj0_km, hlv]]
      exact mulVec_ratio_preserve (matSeqProd_nonneg M hM_nonneg (j 0)) hbi i
    obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin d, l i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hl_ne (funext h)
    have hl_nn := mem_posOrthant.1 hl_pos
    have hi₀_pos : 0 < l i₀ := lt_of_le_of_ne (hl_nn i₀) (Ne.symm hi₀_ne)
    let lam : ℝ := x i₀ / l i₀
    have hlam_nn : 0 ≤ lam := by
      obtain ⟨α, _, hα, _, _, hbi⟩ := hbounds 0
      exact div_nonneg (le_trans (mul_nonneg hα.le hi₀_pos.le) (hbi i₀).1) hi₀_pos.le
    refine ⟨lam, hlam_nn, funext fun i => sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by
      have htend : Tendsto (fun m : ℕ => (1 - c) ^ m * (lam * (c⁻¹ ^ 2 - 1) * l i))
          atTop (𝓝 (0 * (lam * (c⁻¹ ^ 2 - 1) * l i))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hc_le) (by linarith)).mul_const _
      rw [zero_mul] at htend; refine ge_of_tendsto htend (Eventually.of_forall fun m => ?_)
      obtain ⟨α, β, hα, hαβ, hrat, hbi⟩ := hbounds m
      have hα_le : α ≤ lam := (le_div_iff₀ hi₀_pos).2 (hbi i₀).1
      have hlam_le : lam ≤ β := (div_le_iff₀ hi₀_pos).2 (hbi i₀).2
      calc |x i - lam * l i| ≤ (β - α) * l i := abs_le.2
            ⟨by nlinarith only [(hbi i).1, hlam_le, hl_nn i],
             by nlinarith only [(hbi i).2, hα_le, hl_nn i]⟩
        _ = α * (β / α - 1) * l i := by rw [show β - α = α * (β / α - 1) by field_simp [hα.ne']]
        _ ≤ lam * (β / α - 1) * l i := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hα_le (sub_nonneg.2 ((one_le_div hα).2 hαβ))) (hl_nn i)
        _ ≤ lam * ((1 - c) ^ m * (c⁻¹ ^ 2 - 1)) * l i :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat hlam_nn) (hl_nn i)
        _ = (1 - c) ^ m * (lam * (c⁻¹ ^ 2 - 1) * l i) := by ring) (abs_nonneg _)))⟩
  refine ⟨l, hl_pos, hl_ne, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact ⟨0, le_rfl, by simp [hx0]⟩
    · obtain ⟨lam, hlam, rfl⟩ := huniq x hx hx0; exact ⟨lam, hlam, rfl⟩
  · rintro ⟨lam, hlam, rfl⟩; refine Set.mem_iInter.2 fun n => ?_
    obtain ⟨v, hv, hlv⟩ := Set.mem_iInter.1 hl_inter n
    refine ⟨lam • v, mem_posOrthant.2 fun i => mul_nonneg hlam (mem_posOrthant.1 hv i), ?_⟩
    dsimp only at hlv ⊢; rw [Matrix.mulVec_smul, hlv]

/-- Non-vacuity witness for `furstenberg_nested_cones` with `d = 2` and constant positive matrix
`B = !![1, 1; 1, 2]`. -/
theorem furstenberg_nested_cones_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 2]
    ∃ l ∈ posOrthant 2, l ≠ 0 ∧
      (⋂ n : ℕ, (fun v => matSeqProd (fun _ => B) n *ᵥ v) '' posOrthant 2) =
        (fun c : ℝ => c • l) '' Set.Ici (0 : ℝ) := by
  intro B
  have hB_pos : ∀ i j : Fin 2, 0 < B i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hprod_ge1 : ∀ n : ℕ, 1 ≤ matSeqProd (fun _ => B) n 0 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [matSeqProd_succ, Matrix.mul_apply, Fin.sum_univ_two]
      have h01 := matSeqProd_nonneg (fun _ => B) (fun _ i j => (hB_pos i j).le) n 0 1
      dsimp [B]; linarith
  exact furstenberg_nested_cones (by norm_num : 1 ≤ 2) (fun _ => B) (fun _ i j => (hB_pos i j).le)
    (fun n h0 => by have := hprod_ge1 n; rw [h0] at this; norm_num at this) B hB_pos
    (fun m => m) (fun m => m + 1) (fun m => Nat.lt_succ_self m) (fun _ => le_rfl)
    (fun m => by simp [matRangeProd_def])

/-- Every matrix in the parametric `SL(3, ℕ)` family `M_n` has determinant `1`. -/
theorem det_sl3UndecompMatrix (n : ℕ) : (sl3UndecompMatrix n).det = 1 := by
  rw [sl3UndecompMatrix_def, Matrix.det_fin_three]; simp; ring

/-- For `n ≥ 3`, every factorization `A * B = M_n` in `SL(3, ℕ)` is trivial: one of `A` or `B`
is an even permutation matrix. -/
theorem sl3UndecompMatrix_undecomposable {n : ℕ} (hn : 3 ≤ n) (A B : Matrix (Fin 3) (Fin 3) ℤ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hB_nn : ∀ i j, 0 ≤ B i j)
    (hAdet : A.det = 1) (hBdet : B.det = 1) (hAB : A * B = sl3UndecompMatrix n) :
    (∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 ∧ A = σ.permMatrix ℤ) ∨
      (∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 ∧ B = σ.permMatrix ℤ) := by
  rcases sl3_undecomp_abs hn A B hA_nn hB_nn (by simp [hAdet]) (by simp [hBdet]) hAB with
    ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · exact Or.inl ⟨σ, Units.ext (by simpa [← hσ, hAdet] using
      (Matrix.det_permutation (R := ℤ) σ).symm), hσ⟩
  · exact Or.inr ⟨σ, Units.ext (by simpa [← hσ, hBdet] using
      (Matrix.det_permutation (R := ℤ) σ).symm), hσ⟩

/-- For `n ≥ 3`, `M_n` is not equal to any permutation matrix (its `(0, 2)` entry is `n ≥ 3`). -/
theorem sl3UndecompMatrix_ne_permMatrix {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin 3)) :
    sl3UndecompMatrix n ≠ σ.permMatrix ℤ := by
  intro h
  have h02 := congr_fun (congr_fun h 0) 2
  rw [sl3UndecompMatrix_def] at h02
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq] at h02
  split_ifs at h02 <;> omega

/-- Iterating the projective identity of a unimodular continued fraction map `n` times expresses
`liftOne α` as a scalar multiple of the `n`-step matrix product applied to `liftOne (T^[n] α)`. -/
theorem UnimodularCFMap.iterate_eq_mul_liftOne {d : ℕ} (F : UnimodularCFMap d)
    {α : Fin d → ℝ} (hα : α ∈ F.X) (n : ℕ) :
    liftOne α =
      (∏ k ∈ Finset.range n, F.θ (F.T^[k] α)) •
        ((matSeqProd (fun k => (F.A (F.T^[k] α) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)) n).map
          Int.cast *ᵥ liftOne (F.T^[n] α)) := by
  induction n with
  | zero => simp [Matrix.map_one]
  | succ n ih =>
    have hmap : ∀ X Y : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ,
        X.map (Int.cast : ℤ → ℝ) * Y.map Int.cast = (X * Y).map Int.cast := fun X Y =>
      ((Int.castRingHom ℝ).mapMatrix.map_mul X Y).symm
    rw [ih, F.eq_mul_liftOne (F.T^[n] α) (F.mapsTo_X.iterate n hα), Matrix.mulVec_smul, smul_smul,
      Matrix.mulVec_mulVec, hmap, Finset.prod_range_succ, Function.iterate_succ_apply',
      matSeqProd_succ]

/-- Canonical 1-dimensional instantiation of `UnimodularCFMap` by the regular continued fraction
Gauss map `T_G` on `{x : Fin 1 → ℝ | Irrational (x 0) ∧ x 0 ∈ (0, 1)}` (`Wine.tex:1047-1073`). -/
noncomputable def gaussUnimodularCFMap : UnimodularCFMap 1 where
  X := {x : Fin 1 → ℝ | Irrational (x 0) ∧ x 0 ∈ Ioo (0 : ℝ) 1}
  T := fun x _ => GenContFract.gaussMap (x 0)
  A := fun x =>
    ⟨gaussCocycle (x 0), !![-(GenContFract.gaussDigit (x 0)), 1; 1, 0],
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [gaussCocycle_def, Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [gaussCocycle_def, Matrix.mul_apply, Fin.sum_univ_two]⟩
  θ := fun x => x 0
  mapsTo_X := fun x hx => by
    have hirr : Irrational (GenContFract.gaussMap (x 0)) := GenContFract.Irrational.gaussMap hx.1
    have hge : 0 ≤ GenContFract.gaussMap (x 0) := by
      rw [GenContFract.gaussMap_def, GenContFract.genGaussMap_def]; exact Int.fract_nonneg _
    have hlt : GenContFract.gaussMap (x 0) < 1 := by
      rw [GenContFract.gaussMap_def, GenContFract.genGaussMap_def]; exact Int.fract_lt_one _
    exact ⟨hirr, lt_of_le_of_ne hge hirr.ne_zero.symm, hlt⟩
  eq_mul_liftOne := fun x hx => by
    have hstep := gaussCocycle_step hx.2.1
    have hL : liftOne x = ![x 0, 1] := by
      ext i; fin_cases i
      · exact liftOne_castSucc x 0
      · exact liftOne_last x
    have hR : liftOne (fun _ : Fin 1 => GenContFract.gaussMap (x 0)) =
        ![GenContFract.gaussMap (x 0), 1] := by
      ext i; fin_cases i
      · exact liftOne_castSucc (fun _ : Fin 1 => GenContFract.gaussMap (x 0)) 0
      · exact liftOne_last (fun _ : Fin 1 => GenContFract.gaussMap (x 0))
    simpa only [hL, hR] using hstep

end

end Papers.arxiv_2303_07777
