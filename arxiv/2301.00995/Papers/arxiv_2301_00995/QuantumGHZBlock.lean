module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.QuantumGHZ
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (continued): Depth-2 unitary circuit sampling from `|GHZ_{k+1}⟩` (Theorem 5.14)

This module constructs `ghzSamplingCircuit` (depth 2, arity `≤ m`) using the Gram-Schmidt block
unitary `U_{m, π/p}†`, proves Theorem 5.14 (`thm_Urot_majmod_sampling_explicit`), and records the
compiling witness `half_sub_inv_pi_gt_one_sixth` (`1/6 < 1/2 - 1/π`).
-/

public section

namespace Papers.arxiv_2301_00995

open Finset Matrix
open scoped Cslib.Probability.PMF Kronecker

/-! ### Multi-qubit partial operator and fully unitary depth-2 circuit (Theorem 5.12) -/

/-- Block embedding for the `j`-th `m`-qubit block `[j * m, (j + 1) * m)` inside `Fin (k + 1)`. -/
@[expose] def ghzBlockEmb (k m : ℕ) (j : Fin (k / m)) : Fin m ↪ Fin (k + 1) :=
  ⟨fun r => ⟨j.1 * m + r.1, by
      have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
      have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
      nlinarith [r.2]⟩,
    fun a b hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩

@[simp] theorem ghzBlockEmb_val (k m : ℕ) (j : Fin (k / m)) (r : Fin m) :
    (ghzBlockEmb k m j r).1 = j.1 * m + r.1 :=
  rfl

private theorem wireEmb_apply {n : ℕ} (w : Fin n) (i : Fin 1) : wireEmb w i = w :=
  rfl

private theorem norm_sq_expPauliX (α : ℝ) (b c : Bool) :
    ‖expPauliX α b c‖ ^ 2 = if b = c then Real.cos α ^ 2 else Real.sin α ^ 2 := by
  cases b <;> cases c <;>
    simp only [expPauliX_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Depth-2 layered unitary quantum circuit on `k + 1` qubits using Hadamard gates,
`U_{m, π/p}†` gates on `k / m` disjoint blocks of `m` qubits, and `exp(-i π/4 X)` on the last
qubit. Handles arbitrary `k : ℕ` (with `k % m < m` untouched leftover qubits). -/
@[expose] noncomputable def ghzSamplingCircuit (k m : ℕ) (hm : 0 < m) (θ : ℝ)
  (hθ : |Real.sin θ| < 1) :
    LayeredQuantumCircuit (k + 1) where
  layers :=
    [hadamardLayer (k + 1),
     ((List.finRange (k / m)).map fun j =>
        ⟨m, (uRotGate m hm θ hθ)⁻¹, ghzBlockEmb k m j⟩) ++
      [⟨1, expPauliXGate (-Real.pi / 4), wireEmb (Fin.last k)⟩]]
  disjoint_layers := by
    intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact hadamardLayer_disjoint (k + 1)
    · rw [List.pairwise_append]
      refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · rw [List.pairwise_map]
        refine (List.nodup_finRange (k / m)).imp ?_
        intro j₁ j₂ hj r₁ r₂ heq
        have hv : j₁.1 * m + r₁.1 = j₂.1 * m + r₂.1 := congrArg Fin.val heq
        have hlt1 : r₁.1 < m := r₁.2
        have hlt2 : r₂.1 < m := r₂.2
        have hne : j₁.1 ≠ j₂.1 := fun h => hj (Fin.ext h)
        rcases lt_or_gt_of_ne hne with h | h
        · have : (j₁.1 + 1) * m ≤ j₂.1 * m := Nat.mul_le_mul_right m h
          nlinarith
        · have : (j₂.1 + 1) * m ≤ j₁.1 * m := Nat.mul_le_mul_right m h
          nlinarith
      · intro g₁ hg₁ g₂ hg₂ r₁ r₂ heq
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg₁
        simp only [List.mem_singleton] at hg₂
        subst hg₂
        have hv : j.1 * m + r₁.1 = k := by
          have := congrArg Fin.val heq
          simpa [ghzBlockEmb_val, wireEmb_apply, Fin.val_last] using this
        have hlt1 : r₁.1 < m := r₁.2
        have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
        have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
        nlinarith

theorem ghzSamplingCircuit_depth (k m : ℕ) (hm : 0 < m) (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    (ghzSamplingCircuit k m hm θ hθ).depth = 2 :=
  rfl

theorem ghzSamplingCircuit_arityAtMost (k m : ℕ) (hm : 0 < m) (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    (ghzSamplingCircuit k m hm θ hθ).ArityAtMost m := by
  intro L hL g hg
  simp only [ghzSamplingCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; dsimp only; omega
  · rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; exact le_rfl
    · simp only [List.mem_singleton] at h2; subst h2; dsimp only; omega

/-- Helper: partial non-unitary operator applying `M` on the first `D = k / m` blocks of `m`
qubits, identity on the `k % m` leftover qubits, and `exp(-i π/4 X)` on the last qubit. -/
@[expose] noncomputable def blockLayerOperator (k m : ℕ) (M : Matrix (Fin m → Bool) (Fin m →
  Bool) ℂ) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  fun y z =>
    if (∀ i : Fin k, (k / m) * m ≤ i.1 → y i.castSucc = z i.castSucc) then
      (∏ j : Fin (k / m), M (y ∘ ghzBlockEmb k m j) (z ∘ ghzBlockEmb k m j)) *
        expPauliX (-Real.pi / 4) (y (Fin.last k)) (z (Fin.last k))
    else 0

/-- The second layer of `ghzSamplingCircuit` has matrix
`blockLayerOperator k m (uRotMatrix m hm θ)ᴴ`. -/
theorem matrix_ghzSamplingLayer2 (k m : ℕ) (hm : 0 < m) (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    (Cslib.Quantum.Circuit.matrix
      (((List.finRange (k / m)).map fun j =>
          ⟨m, (uRotGate m hm θ hθ)⁻¹, ghzBlockEmb k m j⟩) ++
        [⟨1, expPauliXGate (-Real.pi / 4), wireEmb (Fin.last k)⟩]) : Matrix _ _ ℂ) =
      blockLayerOperator k m (uRotMatrix m hm θ)ᴴ := by
  set U := (uRotGate m hm θ hθ)⁻¹
  set Lblocks := ((List.finRange (k / m)).map fun j => ghzBlockEmb k m j)
  have hblocks_eq : ((List.finRange (k / m)).map fun j =>
      (⟨m, U, ghzBlockEmb k m j⟩ : Cslib.Quantum.PlacedGate (k + 1))) =
      Lblocks.flatMap (Cslib.Quantum.Circuit.mapWires · [⟨m, U, Function.Embedding.refl _⟩]) := by
    simp only [Lblocks, List.flatMap_map, Cslib.Quantum.Circuit.mapWires,
      Cslib.Quantum.PlacedGate.mapWires, List.map_cons, List.map_nil, Function.Embedding.refl_trans]
    induction List.finRange (k / m) with
    | nil => rfl
    | cons a l ih => simp [ih]
  have hpair : Lblocks.Pairwise fun e e' => ∀ r₁ r₂, e r₁ ≠ e' r₂ := by
    simp only [Lblocks, List.pairwise_map]
    refine (List.nodup_finRange (k / m)).imp ?_
    intro j₁ j₂ hj r₁ r₂ heq
    have hv : j₁.1 * m + r₁.1 = j₂.1 * m + r₂.1 := congrArg Fin.val heq
    have hne : j₁.1 ≠ j₂.1 := fun h => hj (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have : (j₁.1 + 1) * m ≤ j₂.1 * m := Nat.mul_le_mul_right m h
      nlinarith [r₁.2, r₂.2]
    · have : (j₂.1 + 1) * m ≤ j₁.1 * m := Nat.mul_le_mul_right m h
      nlinarith [r₁.2, r₂.2]
  ext y z
  rw [Cslib.Quantum.Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply, hblocks_eq]
  -- Last gate only modifies qubit Fin.last k
  have hlast : ∀ w : Fin (k + 1) → Bool,
      (Cslib.Quantum.Circuit.matrix [⟨1, expPauliXGate (-Real.pi / 4), wireEmb (Fin.last k)⟩] :
        Matrix _ _ ℂ) y w =
      if (∀ i : Fin k, y i.castSucc = w i.castSucc) then
        expPauliX (-Real.pi / 4) (y (Fin.last k)) (w (Fin.last k))
      else 0 := by
    intro w
    simp only [Cslib.Quantum.Circuit.matrix, one_mul, Cslib.Quantum.PlacedGate.matrix_apply,
      expPauliXGate_coe, Matrix.submatrix_apply, Equiv.funUnique_apply]
    have hiff : (∀ j : Fin (k + 1),
          (¬ ∃ i : Fin 1, wireEmb (Fin.last k) i = j) → y j = w j) ↔
        ∀ i : Fin k, y i.castSucc = w i.castSucc := by
      constructor
      · intro h i; exact h i.castSucc fun ⟨_, hi⟩ => Fin.castSucc_ne_last i hi.symm
      · intro h j hj
        cases j using Fin.lastCases with
        | last => exact absurd ⟨0, rfl⟩ hj
        | cast i => exact h i
    by_cases h1 : ∀ j : Fin (k + 1), (¬ ∃ i : Fin 1, wireEmb (Fin.last k) i = j) → y j = w j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h1))]; rfl
    · have h2 : ¬ ∀ i : Fin k, y i.castSucc = w i.castSucc := fun h => h1 (hiff.mpr h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  simp_rw [hlast, Cslib.Quantum.Circuit.matrix_flatMap_mapWires _ Lblocks hpair]
  -- Only w = Function.update y (Fin.last k) (z (Fin.last k)) can contribute!
  let w₀ : Fin (k + 1) → Bool := Function.update y (Fin.last k) (z (Fin.last k))
  rw [Finset.sum_eq_single w₀]
  · have hw0_cast : ∀ i : Fin k, y i.castSucc = w₀ i.castSucc := fun i => by
      simp [w₀, Fin.castSucc_ne_last]
    have hw0_last : w₀ (Fin.last k) = z (Fin.last k) := by simp [w₀]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hw0_cast), hw0_last]
    have hcond : (∀ j : Fin (k + 1), (∀ e ∈ Lblocks, ∀ i : Fin m, e i ≠ j) → w₀ j = z j) ↔
        ∀ i : Fin k, (k / m) * m ≤ i.1 → y i.castSucc = z i.castSucc := by
      constructor
      · intro h i hi
        rw [hw0_cast i]
        refine h i.castSucc fun e he r hr => ?_
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
        have hv : j.1 * m + r.1 = i.1 := by
          have := congrArg Fin.val hr
          simpa [ghzBlockEmb_val, Fin.val_castSucc] using this
        have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
        have hlt : j.1 * m + r.1 < (j.1 + 1) * m := by rw [add_mul, one_mul]; omega
        omega
      · intro h j hj
        cases j using Fin.lastCases with
        | last => exact hw0_last
        | cast i =>
          by_cases hi : (k / m) * m ≤ i.1
          · rw [← hw0_cast i]; exact h i hi
          · exfalso
            have hj_lt : i.1 / m < k / m := by
              have : i.1 < (k / m) * m := not_le.mp hi
              exact (Nat.div_lt_iff_lt_mul hm).mpr this
            refine hj (ghzBlockEmb k m ⟨i.1 / m, hj_lt⟩)
              (List.mem_map.mpr ⟨⟨i.1 / m, hj_lt⟩, List.mem_finRange _, rfl⟩)
              ⟨i.1 % m, Nat.mod_lt _ hm⟩ ?_
            apply Fin.ext
            simp only [ghzBlockEmb_val, Fin.val_castSucc]
            exact Nat.div_add_mod' i.1 m
    rw [blockLayerOperator]
    by_cases h1 : ∀ j : Fin (k + 1), (∀ e ∈ Lblocks, ∀ i : Fin m, e i ≠ j) → w₀ j = z j
    · have h2 := hcond.mp h1
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
        mul_comm]
      congr 1
      have hU_mat : (U : Matrix _ _ ℂ) = (uRotMatrix m hm θ)ᴴ := rfl
      rw [← Fin.prod_ofFn]
      have hlist : (Lblocks.map fun e : Fin m ↪ Fin (k + 1) =>
          (Cslib.Quantum.Circuit.matrix [⟨m, U, Function.Embedding.refl _⟩] : Matrix _ _ ℂ)
            (w₀ ∘ ⇑e) (z ∘ ⇑e)) =
          List.ofFn (fun j : Fin (k / m) =>
            (uRotMatrix m hm θ)ᴴ (y ∘ ghzBlockEmb k m j) (z ∘ ghzBlockEmb k m j)) := by
        simp only [Lblocks, List.map_map, List.ofFn_eq_map]
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply]
        have hcomp : w₀ ∘ ghzBlockEmb k m j = y ∘ ghzBlockEmb k m j := by
          funext r
          have hne : ghzBlockEmb k m j r ≠ Fin.last k := by
            intro h
            have hv : j.1 * m + r.1 = k := by
              have := congrArg Fin.val h
              simpa [ghzBlockEmb_val, Fin.val_last] using this
            have h1' : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
            have h2' : (k / m) * m ≤ k := Nat.div_mul_le_self k m
            have hlt : j.1 * m + r.1 < (j.1 + 1) * m := by rw [add_mul, one_mul]; omega
            omega
          simp [w₀, hne]
        rw [hcomp]
        simp [Cslib.Quantum.Circuit.matrix, Cslib.Quantum.PlacedGate.matrix_apply, hU_mat]
        rfl
      rw [hlist]
    · have h2 : ¬ (∀ i : Fin k, (k / m) * m ≤ i.1 → y i.castSucc = z i.castSucc) :=
        fun h => h1 (hcond.mpr h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        mul_zero]
  · intro w _ hw
    split_ifs with h1 h2
    · exfalso; apply hw
      funext j
      cases j using Fin.lastCases with
      | last =>
        dsimp only [w₀]
        rw [Function.update_self]
        refine h2 (Fin.last k) fun e he r hr => ?_
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
        have hv : j.1 * m + r.1 = k := by
          have := congrArg Fin.val hr
          simpa [ghzBlockEmb_val, Fin.val_last] using this
        have h1' : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
        have h2' : (k / m) * m ≤ k := Nat.div_mul_le_self k m
        have hlt : j.1 * m + r.1 < (j.1 + 1) * m := by rw [add_mul, one_mul]; omega
        omega
      | cast i =>
        dsimp only [w₀]
        rw [Function.update_of_ne (Fin.castSucc_ne_last i), h1 i]
    · simp
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ w₀) h

/-- Operator norm bound between `blockLayerOperator k m M` and `blockLayerOperator k m N`:
reduces directly to `fact_operator_tensor_product_bound` on `D = k / m` blocks. -/
theorem opNorm_blockLayerOperator_sub_le (k m : ℕ)
    (M N : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hdiff : opNorm (M - N) ≤ ε) (hM : opNorm M ≤ 1)
    (hDε : ((k / m : ℕ) : ℝ) * ε ≤ 1) :
    opNorm (blockLayerOperator k m M - blockLayerOperator k m N) ≤ 2 * ((k / m : ℕ) : ℝ) * ε := by
  let D : ℕ := k / m
  let r : ℕ := k % m
  have hDm : D * m + r = k := by
    have := Nat.div_add_mod k m
    rw [mul_comm] at this
    exact this
  -- Reindex Fin (k + 1) → Bool as (Fin D → Fin m → Bool) × (Fin r → Bool) × Bool
  let idxEquiv : (Fin (k + 1) → Bool) ≃ (Fin D → Fin m → Bool) × ((Fin r → Bool) × Bool) :=
    { toFun := fun x =>
        (fun j q => x (ghzBlockEmb k m j q),
         (fun i => x ⟨D * m + i.1, by omega⟩, x (Fin.last k)))
      invFun := fun p t =>
        if ht : t.1 < D * m then
          have hm0 : 0 < m := by
            by_contra hm'; push Not at hm'; simp [Nat.le_zero.mp hm'] at ht
          p.1 ⟨t.1 / m, (Nat.div_lt_iff_lt_mul hm0).mpr ht⟩ ⟨t.1 % m, Nat.mod_lt _ hm0⟩
        else if ht2 : t.1 < k then
          p.2.1 ⟨t.1 - D * m, by omega⟩
        else
          p.2.2
      left_inv := fun x => by
        funext t
        by_cases ht : t.1 < D * m
        · have hm0 : 0 < m := by
            by_contra hm'; push Not at hm'; simp [Nat.le_zero.mp hm'] at ht
          simp only [ht, ↓reduceDIte]
          congr 1; apply Fin.ext; simp only [ghzBlockEmb_val]; exact Nat.div_add_mod' t.1 m
        · by_cases ht2 : t.1 < k
          · simp only [ht, ht2, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          · simp only [ht, ht2, ↓reduceDIte]
            congr 1; apply Fin.ext; simp [Fin.val_last]; omega
      right_inv := fun ⟨a, b, c⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext j q
          have hlt : j.1 * m + q.1 < D * m := by
            have h1 : (j.1 + 1) * m ≤ D * m := Nat.mul_le_mul_right m j.2
            have h2 : j.1 * m + q.1 < (j.1 + 1) * m := by rw [add_mul, one_mul]; omega
            omega
          have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hlt)
          simp only [ghzBlockEmb_val, hlt, ↓reduceDIte]
          have hd : (j.1 * m + q.1) / m = j.1 := by
            rw [mul_comm j.1 m, Nat.mul_add_div hm0, Nat.div_eq_of_lt q.2, add_zero]
          have hm' : (j.1 * m + q.1) % m = q.1 := by
            rw [mul_comm j.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
          have h1 : (⟨(j.1 * m + q.1) / m, (Nat.div_lt_iff_lt_mul hm0).mpr hlt⟩ : Fin D) = j :=
            Fin.ext hd
          have h2 : (⟨(j.1 * m + q.1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = q := Fin.ext hm'
          rw [h1, h2]
        · funext i
          have hge : ¬ (D * m + i.1 < D * m) := by omega
          have hlt : D * m + i.1 < k := by omega
          simp only [hge, hlt, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        · have hge : ¬ (k < D * m) := by omega
          simp [Fin.val_last, hge] }
  have hsub : blockLayerOperator k m M - blockLayerOperator k m N =
      ((tensorProdMatrix (fun _ : Fin D => M) - tensorProdMatrix (fun _ : Fin D => N)) ⊗ₖ
        ((1 : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) ⊗ₖ expPauliX (-Real.pi / 4))).submatrix
        idxEquiv idxEquiv := by
    ext y z
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, blockLayerOperator, tensorProdMatrix_apply, idxEquiv, Equiv.coe_fn_mk]
    have hiff : (∀ i : Fin k, (k / m) * m ≤ i.1 → y i.castSucc = z i.castSucc) ↔
        (fun i : Fin r => y ⟨D * m + i.1, by omega⟩) =
          (fun i : Fin r => z ⟨D * m + i.1, by omega⟩) := by
      constructor
      · intro h; funext i
        have hi := h ⟨D * m + i.1, by omega⟩ (by simp [D])
        simpa [Fin.castSucc] using hi
      · intro h i hi
        have hlt : i.1 - D * m < r := by have := hDm; dsimp only [D] at *; omega
        have hi' := congrFun h ⟨i.1 - D * m, hlt⟩
        have heq : (⟨D * m + (i.1 - D * m), by omega⟩ : Fin (k + 1)) = i.castSucc :=
          Fin.ext (by simp [D]; omega)
        simpa [heq] using hi'
    by_cases hc : ∀ i : Fin k, (k / m) * m ≤ i.1 → y i.castSucc = z i.castSucc
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hc)), one_mul]
      change (∏ j : Fin D, M (fun q => y (ghzBlockEmb k m j q))
          (fun q => z (ghzBlockEmb k m j q))) *
          expPauliX (-Real.pi / 4) (y (Fin.last k)) (z (Fin.last k)) -
        (∏ j : Fin D, N (fun q => y (ghzBlockEmb k m j q))
          (fun q => z (ghzBlockEmb k m j q))) *
          expPauliX (-Real.pi / 4) (y (Fin.last k)) (z (Fin.last k)) = _
      ring
    · have hc' : ¬ ((fun i : Fin r => y ⟨D * m + i.1, by omega⟩) =
          (fun i : Fin r => z ⟨D * m + i.1, by omega⟩)) := fun h => hc (hiff.mpr h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc),
        ite_eq_right_of_eq_false _ _ (eq_false hc')]; simp
  rw [hsub, opNorm_submatrix_equiv]
  have hright_le : opNorm ((1 : Matrix (Fin r → Bool) (Fin r →
    Bool) ℂ) ⊗ₖ expPauliX (-Real.pi / 4)) ≤ 1 := by
    have hone : opNorm (1 : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) ≤ 1 := by
      rw [opNorm_le_iff _ zero_le_one]
      intro v; simp
    have hexp : opNorm (expPauliX (-Real.pi / 4)) ≤ 1 := by
      rw [opNorm_le_iff _ zero_le_one]
      intro v
      let hu := Cslib.Quantum.unitaryEquiv ⟨expPauliX (-Real.pi / 4), expPauliX_mem_unitaryGroup _⟩
      have hn : ‖hu v‖ = ‖v‖ := hu.norm_map v
      have heq : Matrix.toEuclideanCLM (𝕜 := ℂ) (expPauliX (-Real.pi / 4)) v = hu v := by
        ext i; simp [hu, Cslib.Quantum.unitaryEquiv_apply]
      rw [heq, hn, one_mul]
    have hnn1 : 0 ≤ opNorm (1 : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) := opNorm_nonneg _
    have hnn2 : 0 ≤ opNorm (expPauliX (-Real.pi / 4)) := opNorm_nonneg _
    exact (opNorm_kronecker_le _ _).trans (by nlinarith)
  have hleft := fact_operator_tensor_product_bound (fun _ : Fin D => M) (fun _ : Fin D => N)
    hε (fun _ => hdiff) (fun _ => hM) hDε
  calc opNorm ((tensorProdMatrix (fun _ : Fin D => M) - tensorProdMatrix (fun _ : Fin D => N)) ⊗ₖ
          ((1 : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) ⊗ₖ expPauliX (-Real.pi / 4)))
      ≤ opNorm (tensorProdMatrix (fun _ : Fin D => M) - tensorProdMatrix (fun _ : Fin D => N)) *
          opNorm ((1 : Matrix (Fin r → Bool) (Fin r → Bool) ℂ) ⊗ₖ expPauliX (-Real.pi / 4)) :=
        opNorm_kronecker_le _ _
    _ ≤ (2 * (D : ℝ) * ε) * 1 :=
        mul_le_mul hleft hright_le (opNorm_nonneg _) (by positivity)
    _ = 2 * (D : ℝ) * ε := mul_one _

/-- Exact amplitude of the partial multi-qubit non-unitary state `blockLayerOperator k m A_{m,θ}†`
applied to `H^{⊗ (k + 1)} |GHZ_{k + 1}⟩`: equals `2^{-k/2} exp(i (-π/4 +
  θ |x_{< Dm}|) X) |parity(x)⟩`. -/
theorem blockLayer_multiNuRot_ghzState_apply (k m : ℕ) (hm : 0 < m) (θ : ℝ)
    (x : Fin k → Bool) (b : Bool) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (blockLayerOperator k m (multiNuRot m θ)ᴴ)
      (Cslib.Quantum.Circuit.eval (hadamardLayer (k + 1)) (ghzState (k + 1)))).ofLp (Fin.snoc x b) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
        expPauliX (-Real.pi / 4 +
          θ * ((∑ i : Fin k, if i.1 < (k / m) * m then (x i).toNat else 0 : ℕ) : ℝ))
          b (parity x) := by
  simp only [toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct]
  rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp, Fintype.sum_prod_type_right]
  simp only [Fin.snocEquiv_apply]
  have hinner : ∀ z : Fin k → Bool,
      ∑ c : Bool, blockLayerOperator k m (multiNuRot m θ)ᴴ (Fin.snoc x b) (Fin.snoc z c) *
        (Cslib.Quantum.Circuit.eval (hadamardLayer (k + 1)) (ghzState (k + 1))).ofLp
          (Fin.snoc z c) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
        (if (∀ i : Fin k, (k / m) * m ≤ i.1 → x i = z i) then
          (∏ j : Fin (k / m),
            (multiNuRot m θ)ᴴ (Fin.snoc x b ∘ ghzBlockEmb k m j)
              (Fin.snoc z (parity z) ∘ ghzBlockEmb k m j)) *
            expPauliX (-Real.pi / 4) b (parity z)
        else 0) := by
    intro z
    simp_rw [eval_hadamardLayer_ghzState]
    rw [Finset.sum_eq_single (parity z)]
    · simp only [↓reduceIte, blockLayerOperator, Fin.snoc_castSucc, Fin.snoc_last]
      split_ifs <;> ring
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  -- Rewrite the product over blocks as a product of single-qubit expPauliX gates!
  let α : Fin k → ℝ := fun i =>
    if hi : i.1 < (k / m) * m then
      let j : Fin (k / m) := ⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr hi⟩
      let q : Fin m := ⟨i.1 % m, Nat.mod_lt _ hm⟩
      if x ⟨j.1 * m + (prevFin q).1, by
        have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
        have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
        nlinarith [(prevFin q).2]⟩ then θ else 0
    else 0
  have hprod_eq : ∀ z : Fin k → Bool,
      (if (∀ i : Fin k, (k / m) * m ≤ i.1 → x i = z i) then
        (∏ j : Fin (k / m),
          (multiNuRot m θ)ᴴ (Fin.snoc x b ∘ ghzBlockEmb k m j)
            (Fin.snoc z (parity z) ∘ ghzBlockEmb k m j)) *
          expPauliX (-Real.pi / 4) b (parity z)
      else 0) =
      (∏ i : Fin k, expPauliX (α i) (x i) (z i)) * expPauliX (-Real.pi / 4) b (parity z) := by
    intro z
    have hrem : ∀ i : Fin k, (k / m) * m ≤ i.1 →
        expPauliX (α i) (x i) (z i) = if x i = z i then 1 else 0 := by
      intro i hi
      have hnot : ¬ (i.1 < (k / m) * m) := not_lt.mpr hi
      simp [α, hnot, expPauliX_apply]
    by_cases htail : ∀ i : Fin k, (k / m) * m ≤ i.1 → x i = z i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true htail)]
      congr 1
      -- Split ∏ i : Fin k into i < D*m and i ≥ D*m
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
        (p := fun i : Fin k => i.1 < (k / m) * m)]
      have htail_one : ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < (k / m) * m),
          expPauliX (α i) (x i) (z i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hge : (k / m) * m ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
        rw [hrem i hge, htail i hge]; simp
      rw [htail_one, mul_one]
      -- Match the product over blocks with the product over i < D*m
      have hblock_adj : ∀ j : Fin (k / m),
          (multiNuRot m θ)ᴴ (Fin.snoc x b ∘ ghzBlockEmb k m j)
            (Fin.snoc z (parity z) ∘ ghzBlockEmb k m j) =
          ∏ q : Fin m, expPauliX (α ⟨j.1 * m + q.1, by
            have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
            have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
            nlinarith [q.2]⟩)
            (x ⟨j.1 * m + q.1, by
              have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
              have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
              nlinarith [q.2]⟩)
            (z ⟨j.1 * m + q.1, by
              have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
              have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
              nlinarith [q.2]⟩) := by
        intro j
        simp only [Matrix.conjTranspose_apply, multiNuRot_apply, star_prod]
        refine Finset.prod_congr rfl fun q _ => ?_
        have hlt_jq : j.1 * m + q.1 < (k / m) * m := by
          have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
          nlinarith [q.2]
        have hlt_k : j.1 * m + q.1 < k := hlt_jq.trans_le (Nat.div_mul_le_self k m)
        have hlt_p : j.1 * m + (prevFin q).1 < k := by
          have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
          have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
          nlinarith [(prevFin q).2]
        have hsnoc_x : (Fin.snoc x b ∘ ghzBlockEmb k m j) q = x ⟨j.1 * m + q.1, hlt_k⟩ := by
          simp only [Function.comp_apply]
          have : ghzBlockEmb k m j q = (⟨j.1 * m + q.1, hlt_k⟩ : Fin k).castSucc := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        have hsnoc_xp : (Fin.snoc x b ∘ ghzBlockEmb k m j) (prevFin q) =
            x ⟨j.1 * m + (prevFin q).1, hlt_p⟩ := by
          simp only [Function.comp_apply]
          have : ghzBlockEmb k m j (prevFin q) =
              (⟨j.1 * m + (prevFin q).1, hlt_p⟩ : Fin k).castSucc := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        have hsnoc_z : (Fin.snoc z (parity z) ∘ ghzBlockEmb k m j) q =
          z ⟨j.1 * m + q.1, hlt_k⟩ := by
          simp only [Function.comp_apply]
          have : ghzBlockEmb k m j q = (⟨j.1 * m + q.1, hlt_k⟩ : Fin k).castSucc := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        rw [hsnoc_x, hsnoc_xp, hsnoc_z]
        have hd : (j.1 * m + q.1) / m = j.1 := by
          rw [mul_comm j.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt q.2, add_zero]
        have hm' : (j.1 * m + q.1) % m = q.1 := by
          rw [mul_comm j.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
        have hα : α ⟨j.1 * m + q.1, hlt_k⟩ =
          if x ⟨j.1 * m + (prevFin q).1, hlt_p⟩ then θ else 0 := by
          simp only [α, hlt_jq, ↓reduceDIte]
          have hidx : (⟨(j.1 * m + q.1) / m * m +
              (prevFin ⟨(j.1 * m + q.1) % m, Nat.mod_lt _ hm⟩).1, by
                have h1 : ((j.1 * m + q.1) / m + 1) * m ≤ (k / m) * m :=
                  Nat.mul_le_mul_right m ((Nat.div_lt_iff_lt_mul hm).mpr hlt_jq)
                have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
                nlinarith [(prevFin ⟨(j.1 * m + q.1) % m, Nat.mod_lt _ hm⟩).2]⟩ : Fin k) =
              ⟨j.1 * m + (prevFin q).1, hlt_p⟩ := by
            apply Fin.ext; dsimp only
            rw [hd]
            exact congrArg (fun a => j.1 * m + (prevFin a).1) (Fin.ext hm')
          rw [hidx]
        rw [hα]
        have hc := congrFun (congrFun (expPauliX_conjTranspose
          (if x ⟨j.1 * m + (prevFin q).1, hlt_p⟩ then -θ else 0))
          (x ⟨j.1 * m + q.1, hlt_k⟩)) (z ⟨j.1 * m + q.1, hlt_k⟩)
        simp only [Matrix.conjTranspose_apply] at hc
        rw [hc]; split_ifs <;> simp
      simp_rw [hblock_adj, ← Fintype.prod_prod_type']
      refine Finset.prod_nbij (fun p : Fin (k / m) × Fin m =>
          (⟨p.1.1 * m + p.2.1, by
            have h1 : (p.1.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m p.1.2
            have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
            nlinarith [p.2.2]⟩ : Fin k)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (p.1.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m p.1.2
        nlinarith [p.2.2]
      · intro p₁ _ p₂ _ heq
        have hv := congrArg Fin.val heq; dsimp at hv
        have hd1 : (p₁.1.1 * m + p₁.2.1) / m = p₁.1.1 := by
          rw [mul_comm p₁.1.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt p₁.2.2, add_zero]
        have hd2 : (p₂.1.1 * m + p₂.2.1) / m = p₂.1.1 := by
          rw [mul_comm p₂.1.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt p₂.2.2, add_zero]
        have hm1 : (p₁.1.1 * m + p₁.2.1) % m = p₁.2.1 := by
          rw [mul_comm p₁.1.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.2]
        have hm2 : (p₂.1.1 * m + p₂.2.1) % m = p₂.2.1 := by
          rw [mul_comm p₂.1.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.2.2]
        exact Prod.ext (Fin.ext (by rw [← hd1, ← hd2, hv])) (Fin.ext (by rw [← hm1, ← hm2, hv]))
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        refine ⟨(⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩, ⟨i.1 % m, Nat.mod_lt _ hm⟩),
          Finset.mem_univ _, Fin.ext ?_⟩
        exact Nat.div_add_mod' i.1 m
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htail)]
      push Not at htail
      obtain ⟨i₀, hi₀, hne⟩ := htail
      symm
      rw [mul_eq_zero]
      left
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hrem i₀ hi₀, hne]
  simp_rw [hprod_eq]
  -- Evaluate the wire-by-wire sum (same induction as idealGHZState_apply)
  have hwire : ∀ (r : ℕ) (β : Fin r → ℝ) (x' : Fin r → Bool) (γ : ℝ) (b' : Bool),
      ∑ z : Fin r → Bool,
          (∏ i : Fin r, expPauliX (β i) (x' i) (z i)) * expPauliX γ b' (parity z) =
        expPauliX (γ + ∑ i : Fin r, β i) b' (parity x') := by
    intro r
    induction r with
    | zero => intro β x' γ b'; simp [parity_eq, hammingWeight_eq, intParity_eq]
    | succ r ih =>
      intro β x' γ b'
      let splitR : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
        { toFun := fun z => (z 0, fun j => z j.succ)
          invFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
          left_inv := fun z => by ext i; cases i using Fin.cases <;> simp
          right_inv := fun ⟨a, q⟩ => by ext <;> simp }
      rw [← Equiv.sum_comp splitR.symm, Fintype.sum_prod_type]
      dsimp only [splitR, Equiv.coe_fn_symm_mk]
      have hpar_cons : ∀ (a : Bool) (q : Fin r → Bool),
          parity (Fin.cons a q) = xor a (parity q) := by
        intro a q; simp only [parity_eq, hammingWeight_eq]
        rw [Fin.sum_univ_succ, Nat.cast_add, intParity_add]
        congr 1; cases a <;> simp [intParity_eq]
      have hstep : ∀ a : Bool,
          ∑ q : Fin r → Bool,
            (∏ i : Fin (r + 1), expPauliX (β i) (x' i) (Fin.cons (α := fun _ => Bool) a q i)) *
              expPauliX γ b' (parity (Fin.cons a q)) =
          expPauliX (β 0) (x' 0) a *
            expPauliX (γ + ∑ i : Fin r, β i.succ) (xor b' a) (parity (fun i => x' i.succ)) := by
        intro a
        have hsym : ∀ c : Bool, expPauliX γ b' (xor a c) = expPauliX γ (xor b' a) c := by
          intro c; cases a <;> cases b' <;> cases c <;> simp [expPauliX_apply]
        have hpt : ∀ q : Fin r → Bool,
            (∏ i : Fin (r + 1), expPauliX (β i) (x' i) (Fin.cons (α := fun _ => Bool) a q i)) *
              expPauliX γ b' (parity (Fin.cons a q)) =
            expPauliX (β 0) (x' 0) a *
              ((∏ i : Fin r, expPauliX (β i.succ) (x' i.succ) (q i)) *
                expPauliX γ (xor b' a) (parity q)) := by
          intro q
          rw [Fin.prod_univ_succ, hpar_cons, hsym]
          simp [Fin.cons_zero, Fin.cons_succ]; ring
        simp_rw [hpt, ← Finset.mul_sum, ih]
      simp_rw [hstep, Fin.sum_univ_succ]
      have hpar_x : parity x' = xor (x' 0) (parity (fun i => x' i.succ)) := by
        have hx' : x' = Fin.cons (x' 0) (fun i => x' i.succ) := by
          ext i; cases i using Fin.cases <;> simp
        conv_lhs => rw [hx']
        exact hpar_cons _ _
      rw [hpar_x, show γ + (β 0 + ∑ i : Fin r, β i.succ) =
        β 0 + (γ + ∑ i : Fin r, β i.succ) by ring]
      cases h0 : x' 0 <;> cases b' <;> cases hpx : parity (fun i => x' i.succ) <;>
        simp [expPauliX_apply, Complex.cos_add, Complex.sin_add] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [hwire]
  congr 2
  -- Show ∑ i : Fin k, α i = θ * ∑ i < D * m, (x i).toNat
  have hsum_α : ∑ i : Fin k, α i =
      ∑ j : Fin (k / m), ∑ q : Fin m,
        if x ⟨j.1 * m + (prevFin q).1, by
          have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
          have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
          nlinarith [(prevFin q).2]⟩ then θ else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin k => i.1 < (k / m) * m)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < (k / m) * m), α i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp [α, (Finset.mem_filter.mp hi).2]
    rw [h0, add_zero, ← Fintype.sum_prod_type']
    symm
    refine Finset.sum_nbij (fun p : Fin (k / m) × Fin m =>
        (⟨p.1.1 * m + p.2.1, by
          have h1 : (p.1.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m p.1.2
          have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
          nlinarith [p.2.2]⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro p _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (p.1.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m p.1.2
      nlinarith [p.2.2]
    · intro p₁ _ p₂ _ heq
      have hv := congrArg Fin.val heq; dsimp at hv
      have hd1 : (p₁.1.1 * m + p₁.2.1) / m = p₁.1.1 := by
        rw [mul_comm p₁.1.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt p₁.2.2, add_zero]
      have hd2 : (p₂.1.1 * m + p₂.2.1) / m = p₂.1.1 := by
        rw [mul_comm p₂.1.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt p₂.2.2, add_zero]
      have hm1 : (p₁.1.1 * m + p₁.2.1) % m = p₁.2.1 := by
        rw [mul_comm p₁.1.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.2]
      have hm2 : (p₂.1.1 * m + p₂.2.1) % m = p₂.2.1 := by
        rw [mul_comm p₂.1.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.2.2]
      exact Prod.ext (Fin.ext (by rw [← hd1, ← hd2, hv])) (Fin.ext (by rw [← hm1, ← hm2, hv]))
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      refine ⟨(⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩, ⟨i.1 % m, Nat.mod_lt _ hm⟩),
        Finset.mem_univ _, Fin.ext ?_⟩
      exact Nat.div_add_mod' i.1 m
    · intro p _
      have hlt : p.1.1 * m + p.2.1 < (k / m) * m := by
        have h1 : (p.1.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m p.1.2
        have h2 : p.1.1 * m + p.2.1 < (p.1.1 + 1) * m := by rw [add_mul, one_mul]; omega
        omega
      have hd : (p.1.1 * m + p.2.1) / m = p.1.1 := by
        rw [mul_comm p.1.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.2, add_zero]
      have hm' : (p.1.1 * m + p.2.1) % m = p.2.1 := by
        rw [mul_comm p.1.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
      simp only [α, hlt, ↓reduceDIte, hd, hm']
  rw [hsum_α]
  have hprev_bij : Function.Bijective (prevFin (m := m)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro a b hab
    have hval : (a.1 + m - 1) % m = (b.1 + m - 1) % m := congrArg Fin.val hab
    apply Fin.ext
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · omega
    · have h1 : (a.1 + m - 1) % m = m - 1 := by
        rw [ha, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (b.1 + m - 1) % m = b.1 - 1 := by
        rw [show b.1 + m - 1 = (b.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (a.1 + m - 1) % m = a.1 - 1 := by
        rw [show a.1 + m - 1 = (a.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (b.1 + m - 1) % m = m - 1 := by
        rw [hb, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      omega
    · have h1 : (a.1 + m - 1) % m = a.1 - 1 := by
        rw [show a.1 + m - 1 = (a.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (b.1 + m - 1) % m = b.1 - 1 := by
        rw [show b.1 + m - 1 = (b.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
  have hreidx : ∑ j : Fin (k / m), ∑ q : Fin m,
        (if x ⟨j.1 * m + (prevFin q).1, by
          have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
          have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
          nlinarith [(prevFin q).2]⟩ then θ else 0) =
      ∑ j : Fin (k / m), ∑ q : Fin m,
        (if x ⟨j.1 * m + q.1, by
          have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
          have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
          nlinarith [q.2]⟩ then θ else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Equiv.sum_comp (Equiv.ofBijective prevFin hprev_bij)
      (fun q => if x ⟨j.1 * m + q.1, by
        have h1 : (j.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m j.2
        have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
        nlinarith [q.2]⟩ then θ else 0)
  rw [hreidx, ← Fintype.sum_prod_type', Nat.cast_sum, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : Fin k => i.1 < (k / m) * m)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < (k / m) * m),
      θ * ((if i.1 < (k / m) * m then (x i).toNat else 0 : ℕ) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
  simp only [hzero, add_zero]
  refine Finset.sum_nbij (fun p : Fin (k / m) × Fin m =>
      (⟨p.1.1 * m + p.2.1, by
        have h1 : (p.1.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m p.1.2
        have h2 : (k / m) * m ≤ k := Nat.div_mul_le_self k m
        nlinarith [p.2.2]⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro p _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : (p.1.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m p.1.2
    have h2 : p.1.1 * m + p.2.1 < (p.1.1 + 1) * m := by rw [add_mul, one_mul]; omega
    omega
  · intro p₁ _ p₂ _ heq
    have hv := congrArg Fin.val heq; dsimp at hv
    have hd1 : (p₁.1.1 * m + p₁.2.1) / m = p₁.1.1 := by
      rw [mul_comm p₁.1.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt p₁.2.2, add_zero]
    have hd2 : (p₂.1.1 * m + p₂.2.1) / m = p₂.1.1 := by
      rw [mul_comm p₂.1.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt p₂.2.2, add_zero]
    have hm1 : (p₁.1.1 * m + p₁.2.1) % m = p₁.2.1 := by
      rw [mul_comm p₁.1.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.2]
    have hm2 : (p₂.1.1 * m + p₂.2.1) % m = p₂.2.1 := by
      rw [mul_comm p₂.1.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.2.2]
    exact Prod.ext (Fin.ext (by rw [← hd1, ← hd2, hv])) (Fin.ext (by rw [← hm1, ← hm2, hv]))
  · intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    refine ⟨(⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩, ⟨i.1 % m, Nat.mod_lt _ hm⟩),
      Finset.mem_univ _, Fin.ext ?_⟩
    exact Nat.div_add_mod' i.1 m
  · intro p _
    have hlt : p.1.1 * m + p.2.1 < (k / m) * m := by
      have h1 : (p.1.1 + 1) * m ≤ (k / m) * m := Nat.mul_le_mul_right m p.1.2
      have h2 : p.1.1 * m + p.2.1 < (p.1.1 + 1) * m := by rw [add_mul, one_mul]; omega
      omega
    simp only [hlt, ↓reduceIte]
    cases x ⟨p.1.1 * m + p.2.1, _⟩ <;> simp

/-- Corollary 5.6 (`cor:multiNUrot_majmod_sampling`): when `k = D * m`, the multi-qubit
non-unitary state equals `idealGHZState (D * m) (π / p)` identically, hence satisfies the exact
same TVD bound. -/
theorem cor_multiNUrot_majmod_sampling {p D m : ℕ} (_hp : Nat.Prime p) (_hodd : p % 2 = 1)
    (hm : 0 < m) :
    Matrix.toEuclideanCLM (𝕜 :=
      ℂ) (blockLayerOperator (D * m) m (multiNuRot m (Real.pi / (p : ℝ)))ᴴ)
        (Cslib.Quantum.Circuit.eval (hadamardLayer (D * m + 1)) (ghzState (D * m + 1))) =
      idealGHZState (D * m) (Real.pi / (p : ℝ)) := by
  ext y
  have hy := Fin.snoc_init_self y
  rw [← hy, blockLayer_multiNuRot_ghzState_apply (D * m) m hm, idealGHZState_apply]
  congr 4
  have hdiv : (D * m) / m * m = D * m := by rw [Nat.mul_div_cancel D hm]
  rw [hdiv]
  simp only [hammingWeight_eq]
  norm_cast
  refine Finset.sum_congr rfl fun i _ => by simp [i.2]

/-- Lipschitz bound `|cos² u - cos² v| ≤ |u - v|`. -/
theorem abs_cos_sq_sub_cos_sq_le (u v : ℝ) :
    |Real.cos u ^ 2 - Real.cos v ^ 2| ≤ |u - v| := by
  have h1 : Real.cos u ^ 2 - Real.cos v ^ 2 = (Real.cos (2 * u) - Real.cos (2 * v)) / 2 := by
    have hu := Real.cos_two_mul u
    have hv := Real.cos_two_mul v
    linarith
  rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlip : |Real.cos (2 * u) - Real.cos (2 * v)| ≤ |2 * u - 2 * v| :=
    Real.abs_cos_sub_cos_le (2 * u) (2 * v)
  have h2 : |2 * u - 2 * v| = 2 * |u - v| := by
    rw [show 2 * u - 2 * v = 2 * (u - v) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Theorem 5.12 (`thm:Urot_majmod_sampling`), explicit quantitative form for all `k : ℕ`,
`m ≥ 1`, and odd prime `p ≥ 3`: the depth-2 unitary circuit `ghzSamplingCircuit` of arity `≤ m`
on `|GHZ_{k + 1}⟩` samples from `(X, majmod_p(X) ⊕ parity(X))` within explicit TVD
`1/2 - 1/π + 1/(2p) + 2 √p exp(-k/p²) + m π / p + 4 (k / m) √(2^m) (π / p)^m`. -/
theorem thm_Urot_majmod_sampling_explicit {p k m : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    (hm : 0 < m)
    (hsmall : ((k / m : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m) * (Real.pi / (p : ℝ)) ^ m) ≤ 1) :
    have hθ : |Real.sin (Real.pi / (p : ℝ))| < 1 := by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have := hp.two_le; exact_mod_cast (show 3 ≤ p by omega)
      have hpos : 0 < Real.pi / (p : ℝ) := by positivity
      have hlt : Real.pi / (p : ℝ) < Real.pi / 2 := by
        exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos]))]
      have hlt1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos, hpos] : -(Real.pi / 2) ≤ Real.pi / (p : ℝ)) le_rfl hlt
      simpa [Real.sin_pi_div_two] using hlt1
    tvd ((ghzSamplingCircuit k m hm (Real.pi / (p : ℝ)) hθ).measureState
          (ghzState (k + 1)) (norm_ghzState (Nat.succ_pos k)))
        (targetDist (majmodParity p (n := k))) ≤
      1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) +
        2 * Real.sqrt p * Real.exp (-(k : ℝ) / (p : ℝ) ^ 2) +
        (m : ℝ) * Real.pi / (p : ℝ) +
        4 * ((k / m : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ m) * (Real.pi / (p : ℝ)) ^ m := by
  intro hθ
  set θ : ℝ := Real.pi / (p : ℝ)
  set ψH := Cslib.Quantum.Circuit.eval (hadamardLayer (k + 1)) (ghzState (k + 1))
  have hψH_norm : ‖ψH‖ = 1 := by
    simp [ψH, norm_ghzState (Nat.succ_pos k)]
  set ψU := (ghzSamplingCircuit k m hm θ hθ).eval (ghzState (k + 1))
  have hψU_norm : ‖ψU‖ = 1 := by
    simp [ψU, LayeredQuantumCircuit.eval_eq, norm_ghzState (Nat.succ_pos k)]
  set ψA := Matrix.toEuclideanCLM (𝕜 := ℂ) (blockLayerOperator k m (multiNuRot m θ)ᴴ) ψH
  have h2k : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k‖ ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
    rw [norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, inv_pow,
      ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num)]
  have hψA_norm : ‖ψA‖ = 1 := by
    have hsq : ‖ψA‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp,
        Fintype.sum_prod_type_right]
      simp only [Fin.snocEquiv_apply]
      have hinner : ∀ x : Fin k → Bool,
          ∑ b : Bool, ‖ψA.ofLp (Fin.snoc x b)‖ ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
        intro x
        dsimp only [ψA, ψH]
        simp_rw [blockLayer_multiNuRot_ghzState_apply k m hm, norm_mul, mul_pow, h2k,
          ← Finset.mul_sum]
        have hunit : ∑ b : Bool,
            ‖expPauliX (-Real.pi / 4 + θ * ((∑ i : Fin k, if i.1 < (k / m) * m then
              (x i).toNat else 0 : ℕ) : ℝ)) b (parity x)‖ ^ 2 = 1 := by
          simp_rw [norm_sq_expPauliX, Fintype.sum_bool]
          cases parity x <;>
            simp [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]
        rw [hunit, mul_one]
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    nlinarith [norm_nonneg ψA]
  -- Step 1: TVD(measure ψU, measure ψA) ≤ 2 ‖ψU - ψA‖ ≤ 4 (k / m) √(2^m) θ^m
  have hψU_eq : ψU = Matrix.toEuclideanCLM (𝕜 :=
    ℂ) (blockLayerOperator k m (uRotMatrix m hm θ)ᴴ) ψH := by
    change Cslib.Quantum.Circuit.eval (ghzSamplingCircuit k m hm θ hθ).toCircuit (ghzState (k +
      1)) = _
    have hflat : (ghzSamplingCircuit k m hm θ hθ).toCircuit =
        hadamardLayer (k + 1) ++
          (((List.finRange (k / m)).map fun j =>
            ⟨m, (uRotGate m hm θ hθ)⁻¹, ghzBlockEmb k m j⟩) ++
          [⟨1, expPauliXGate (-Real.pi / 4), wireEmb (Fin.last k)⟩]) := by
      simp [LayeredQuantumCircuit.toCircuit_eq, ghzSamplingCircuit]
    rw [hflat, Cslib.Quantum.Circuit.eval_append]
    ext y
    change (Cslib.Quantum.Circuit.eval _ ψH).ofLp y = _
    rw [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply]
    simp only [toEuclideanCLM_ofLp, matrix_ghzSamplingLayer2 k m hm θ hθ]
  set ε : ℝ := Real.sqrt ((2 : ℝ) ^ m) * θ ^ m
  have hθ_nn : 0 ≤ θ := by positivity
  have hε_nn : 0 ≤ ε := by positivity
  have hU_op : opNorm (uRotMatrix m hm θ)ᴴ ≤ 1 := by
    rw [opNorm_conjTranspose, opNorm_le_iff _ zero_le_one]
    intro v
    let hu := Cslib.Quantum.unitaryEquiv (uRotGate m hm θ hθ)
    have hn : ‖hu v‖ = ‖v‖ := hu.norm_map v
    have heq : Matrix.toEuclideanCLM (𝕜 := ℂ) (uRotMatrix m hm θ) v = hu v := by
      ext i; simp [hu, uRotGate_coe, Cslib.Quantum.unitaryEquiv_apply]
    rw [heq, hn, one_mul]
  have hdiff_op : opNorm ((uRotMatrix m hm θ)ᴴ - (multiNuRot m θ)ᴴ) ≤ ε := by
    have hsub_eq : (uRotMatrix m hm θ)ᴴ - (multiNuRot m θ)ᴴ =
      (-(multiNuRot m θ - uRotMatrix m hm θ))ᴴ := by
      rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_sub]; abel
    rw [hsub_eq, opNorm_conjTranspose]
    have hneg : opNorm (-(multiNuRot m θ - uRotMatrix m hm θ)) =
        opNorm (multiNuRot m θ - uRotMatrix m hm θ) := by
      simp only [opNorm_eq]; rw [map_neg, norm_neg]
    rw [hneg]
    have hF := (lem_frobenius_Urot_NUrot_bound hm hθ).2
    rw [abs_of_nonneg hθ_nn] at hF
    exact (fact_frobenius_operator_bound _).trans hF
  have hstep1 : tvd ((ghzSamplingCircuit k m hm θ hθ).measureState (ghzState (k + 1))
        (norm_ghzState (Nat.succ_pos k))) (Cslib.Quantum.measure ψA hψA_norm) ≤
      4 * ((k / m : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ m) * θ ^ m := by
    change tvd (Cslib.Quantum.measure ψU hψU_norm) (Cslib.Quantum.measure ψA hψA_norm) ≤ _
    refine (tvd_measure_le_two_mul_norm_sub ψU ψA hψU_norm hψA_norm).trans ?_
    have hnorm_sub : ‖ψU - ψA‖ ≤ 2 * ((k / m : ℕ) : ℝ) * ε := by
      rw [hψU_eq]
      have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) (blockLayerOperator k m (uRotMatrix m hm θ)ᴴ) ψH -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (blockLayerOperator k m (multiNuRot m θ)ᴴ) ψH =
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            (blockLayerOperator k m (uRotMatrix m hm θ)ᴴ -
              blockLayerOperator k m (multiNuRot m θ)ᴴ) ψH := by
        rw [map_sub]; rfl
      rw [hlin]
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
              (blockLayerOperator k m (uRotMatrix m hm θ)ᴴ -
                blockLayerOperator k m (multiNuRot m θ)ᴴ) ψH‖
          ≤ opNorm (blockLayerOperator k m (uRotMatrix m hm θ)ᴴ -
              blockLayerOperator k m (multiNuRot m θ)ᴴ) * ‖ψH‖ := norm_mulVec_le_opNorm _ _
        _ = opNorm (blockLayerOperator k m (uRotMatrix m hm θ)ᴴ -
              blockLayerOperator k m (multiNuRot m θ)ᴴ) := by rw [hψH_norm, mul_one]
        _ ≤ 2 * ((k / m : ℕ) : ℝ) * ε :=
            opNorm_blockLayerOperator_sub_le k m _ _ hε_nn hdiff_op hU_op hsmall
    linarith [show 4 * ((k / m : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ m) * θ ^ m =
      2 * (2 * ((k / m : ℕ) : ℝ) * ε) by simp only [ε]; ring]
  -- Step 2: TVD(measure ψA, measure (idealGHZState k θ)) ≤ m * θ
  have hstep2 : tvd (Cslib.Quantum.measure ψA hψA_norm)
      (Cslib.Quantum.measure (idealGHZState k θ) (norm_idealGHZState k θ)) ≤ (m : ℝ) * θ := by
    rw [tvd_eq_half_sum, ← (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type_right]
    simp only [Fin.snocEquiv_apply]
    have hinner : ∀ x : Fin k → Bool,
        ∑ b : Bool, |(Cslib.Quantum.measure ψA hψA_norm (Fin.snoc x b)).toReal -
            (Cslib.Quantum.measure (idealGHZState k θ) (norm_idealGHZState k θ)
              (Fin.snoc x b)).toReal| ≤
          2 * ((2 : ℝ) ^ k)⁻¹ * ((m : ℝ) * θ) := by
      intro x
      set w₁ : ℕ := ∑ i : Fin k, if i.1 < (k / m) * m then (x i).toNat else 0
      set w₂ : ℕ := hammingWeight x
      have hw_le : w₁ ≤ w₂ := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
      have hw_diff : w₂ - w₁ < m := by
        have hsub_eq : w₂ - w₁ = ∑ i : Fin k, if i.1 < (k / m) * m then 0 else (x i).toNat := by
          have hadd : w₁ + ∑ i : Fin k, (if i.1 < (k / m) * m then 0 else (x i).toNat) = w₂ := by
            simp only [w₁, w₂, hammingWeight_eq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
          omega
        rw [hsub_eq]
        have hle_card : ∑ i : Fin k, (if i.1 < (k / m) * m then 0 else (x i).toNat) ≤
            (Finset.univ.filter fun i : Fin k => ¬ i.1 < (k / m) * m).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_le_sum fun i _ => by split_ifs <;> cases x i <;> simp
        have hcard : (Finset.univ.filter fun i : Fin k => ¬ i.1 < (k / m) * m).card = k % m := by
          have himg : (Finset.univ.filter fun i : Fin k => ¬ i.1 < (k / m) * m).image Fin.val =
              Finset.Ico ((k / m) * m) k := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Ico]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact ⟨not_lt.mp hi, i.2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨t, h2⟩, not_lt.mpr h1, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
          have := Nat.div_add_mod k m
          rw [mul_comm] at this
          omega
        exact (hle_card.trans_eq hcard).trans_lt (Nat.mod_lt k hm)
      set u := -Real.pi / 4 + θ * (w₁ : ℝ)
      set v := -Real.pi / 4 + θ * (w₂ : ℝ)
      have huv : |u - v| ≤ (m : ℝ) * θ := by
        have hdiff : u - v = -(((w₂ - w₁ : ℕ) : ℝ) * θ) := by
          simp only [u, v, Nat.cast_sub hw_le]; ring
        rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw_diff.le) hθ_nn
      have hampA (b : Bool) : (Cslib.Quantum.measure ψA hψA_norm (Fin.snoc x b)).toReal =
          ((2 : ℝ) ^ k)⁻¹ * (if b = parity x then Real.cos u ^ 2 else Real.sin u ^ 2) := by
        rw [Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
        have hval := blockLayer_multiNuRot_ghzState_apply k m hm θ x b
        change ‖ψA.ofLp (Fin.snoc x b)‖ ^ 2 = _
        rw [show ψA.ofLp (Fin.snoc x b) = _ from hval, norm_mul, mul_pow, h2k]
        congr 1
        exact norm_sq_expPauliX u b (parity x)
      have hampI (b : Bool) :
          (Cslib.Quantum.measure (idealGHZState k θ) (norm_idealGHZState k θ)
            (Fin.snoc x b)).toReal =
          ((2 : ℝ) ^ k)⁻¹ * (if b = parity x then Real.cos v ^ 2 else Real.sin v ^ 2) := by
        rw [Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
        rw [idealGHZState_apply, norm_mul, mul_pow, h2k]
        congr 1
        exact norm_sq_expPauliX v b (parity x)
      rw [Fintype.sum_bool, hampA true, hampA false, hampI true, hampI false]
      have hsin_eq : Real.sin u ^ 2 - Real.sin v ^ 2 = -(Real.cos u ^ 2 - Real.cos v ^ 2) := by
        linarith [Real.cos_sq_add_sin_sq u, Real.cos_sq_add_sin_sq v]
      have hlip := (abs_cos_sq_sub_cos_sq_le u v).trans huv
      have hp0 : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
      cases parity x <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      · rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hp0, hsin_eq, abs_neg]
        nlinarith
      · rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hp0, hsin_eq, abs_neg]
        nlinarith
    calc (1 / 2 : ℝ) * ∑ x : Fin k → Bool,
            ∑ b : Bool, |(Cslib.Quantum.measure ψA hψA_norm (Fin.snoc x b)).toReal -
              (Cslib.Quantum.measure (idealGHZState k θ) (norm_idealGHZState k θ)
                (Fin.snoc x b)).toReal|
        ≤ (1 / 2 : ℝ) * ∑ _x : Fin k → Bool, (2 * ((2 : ℝ) ^ k)⁻¹ * ((m : ℝ) * θ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hinner x) (by norm_num)
      _ = (m : ℝ) * θ := by
          simp [Finset.sum_const]
          have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [hpos]
  -- Step 3: combine via triangle inequality with Theorem 5.2
  have hstep3 := thm_NUrot_majmod_sampling (k := k) hp hodd
  have htri1 := dist_triangle
    ((ghzSamplingCircuit k m hm θ hθ).measureState (ghzState (k +
      1)) (norm_ghzState (Nat.succ_pos k)))
    (Cslib.Quantum.measure ψA hψA_norm)
    (targetDist (majmodParity p (n := k)))
  have htri2 := dist_triangle
    (Cslib.Quantum.measure ψA hψA_norm)
    (Cslib.Quantum.measure (idealGHZState k θ) (norm_idealGHZState k θ))
    (targetDist (majmodParity p (n := k)))
  have hmt : (m : ℝ) * θ = (m : ℝ) * Real.pi / (p : ℝ) := by simp only [θ]; ring
  linarith [htri1, htri2, hstep1, hstep2, hstep3, hmt]

/-- Witness for the introduction constant rounding note: `1 / 6 < 1 / 2 - 1 / π` since `π > 3`. -/
theorem half_sub_inv_pi_gt_one_sixth : (1 / 6 : ℝ) < 1 / 2 - 1 / Real.pi := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hinv : 1 / Real.pi < 1 / 3 :=
    one_div_lt_one_div_of_lt (by norm_num) hpi
  linarith

end Papers.arxiv_2301_00995
