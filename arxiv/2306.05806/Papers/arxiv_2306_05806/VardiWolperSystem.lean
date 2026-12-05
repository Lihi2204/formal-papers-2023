module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.VardiWolperSCC
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Invertible Integer Linear System and Cramer's Rule for `PCTL*(◇,□)`

Using the Perron–Frobenius SCC classification from `VardiWolperSCC`, this module constructs the
invertible `(N + 1) × (N + 1)` integer linear system `vwIntSysMat` for evaluating a `PCTL*(◇,□)`
path DAG node on a finite DTMC, bounds all entries by the common denominator `D`, proves
`det(vwIntSysMat) ≠ 0`, and establishes Cramer's rule recovering the exact path satisfaction
probability `M.prob s_init {π | Φ.Sat M π}`.

## Main definitions

* `vwIntSysMat`, `vwIntSysRHS`: `(N + 1) × (N + 1)` integer linear system.

## Main results

* `vwIntSysMat_entry_abs_le`: uniform entry bound `|entry| ≤ D` for Hadamard/Csanky bounds.
* `vwIntSysMat_det_ne_zero`: the integer system matrix is invertible (`det ≠ 0`).
* `vwIntSysMat_cramer_prob`: Cramer's rule recovers `M.prob s_init {π | Φ.Sat M π}`.
-/

public section

namespace Papers.arxiv_2306_05806

open MeasureTheory Finset
open scoped ENNReal NNReal Matrix

/-! ### Invertible `(N + 1) × (N + 1)` Integer Linear System and Cramer's Rule -/

/-- The `(N + 1) × (N + 1)` integer linear system matrix for evaluating path node `pathRoot`
from initial state `s_init` on the Vardi–Wolper product of size `N = n * 2 ^ k`. -/
@[expose] noncomputable def vwIntSysMat {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ) (D : ℕ)
    (A_int : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ)
    (s_init : Fin n) (pathRoot : Fin k) :
    Matrix (Fin (n * 2 ^ k + 1)) (Fin (n * 2 ^ k + 1)) ℤ := by
  classical
  exact
    let N := n * 2 ^ k
    let e := vwEquiv n k
    fun i j =>
      if hi : i.1 < N then
        let u : Fin N := ⟨i.1, hi⟩
        if hj : j.1 < N then
          let v : Fin N := ⟨j.1, hj⟩
          if e u ∈ vwVZero P nodes then
            if u = v then 1 else 0
          else if e u ∈ vwVRec P nodes then
            if vwIsSCCMin P u then
              if (e v).1 = (e u).1 ∧ e v ∈ vwSCC P (e u) then 1 else 0
            else
              (if u = v then (D : ℤ) else 0) - (if e v ∈ vwSCC P (e u) then A_int u v else 0)
          else
            (if u = v then (D : ℤ) else 0) - A_int u v
        else 0
      else
        if hj : j.1 < N then
          let v : Fin N := ⟨j.1, hj⟩
          if (e v).1 = s_init ∧ (e v).2 pathRoot = true then -1 else 0
        else 1

/-- The `(N + 1)`-vector integer right-hand side for `vwIntSysMat`: `1` at the unique minimum
representative of each accepting recurrent SCC, and `0` elsewhere. -/
@[expose] noncomputable def vwIntSysRHS {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ) :
    Fin (n * 2 ^ k + 1) → ℤ := by
  classical
  exact
    let N := n * 2 ^ k
    let e := vwEquiv n k
    fun i =>
      if hi : i.1 < N then
        let u : Fin N := ⟨i.1, hi⟩
        if e u ∈ vwVRec P nodes ∧ vwIsSCCMin P u then 1 else 0
      else 0

theorem vwIntSysMat_castSucc_last {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ) (D : ℕ)
    (A_int : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ)
    (s_init : Fin n) (pathRoot : Fin k) (u : Fin (n * 2 ^ k)) :
    vwIntSysMat nodes k P D A_int s_init pathRoot u.castSucc (Fin.last _) = 0 := by
  simp [vwIntSysMat, u.2]

theorem vwIntSysMat_last_last {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ) (D : ℕ)
    (A_int : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ)
    (s_init : Fin n) (pathRoot : Fin k) :
    vwIntSysMat nodes k P D A_int s_init pathRoot (Fin.last _) (Fin.last _) = 1 := by
  simp [vwIntSysMat]

theorem vwIntSysMat_last_castSucc {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ) (D : ℕ)
    (A_int : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ)
    (s_init : Fin n) (pathRoot : Fin k) (v : Fin (n * 2 ^ k)) :
    vwIntSysMat nodes k P D A_int s_init pathRoot (Fin.last _) v.castSucc =
      if (vwEquiv n k v).1 = s_init ∧ (vwEquiv n k v).2 pathRoot = true then -1 else 0 := by
  simp [vwIntSysMat, v.2]

theorem vwIntSysMat_castSucc_castSucc {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ) (D : ℕ)
    (A_int : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ)
    (s_init : Fin n) (pathRoot : Fin k) (u v : Fin (n * 2 ^ k)) :
    vwIntSysMat nodes k P D A_int s_init pathRoot u.castSucc v.castSucc =
      @ite ℤ (vwEquiv n k u ∈ vwVZero P nodes) (Classical.propDecidable _)
        (if u = v then 1 else 0)
        (@ite ℤ (vwEquiv n k u ∈ vwVRec P nodes) (Classical.propDecidable _)
          (@ite ℤ (vwIsSCCMin P u) (Classical.propDecidable _)
            (@ite ℤ ((vwEquiv n k v).1 = (vwEquiv n k u).1 ∧
                vwEquiv n k v ∈ vwSCC P (vwEquiv n k u)) (Classical.propDecidable _) 1 0)
            ((if u = v then (D : ℤ) else 0) -
              @ite ℤ (vwEquiv n k v ∈ vwSCC P (vwEquiv n k u))
                (Classical.propDecidable _) (A_int u v) 0))
          ((if u = v then (D : ℤ) else 0) - A_int u v)) := by
  unfold vwIntSysMat
  simp only [Fin.val_castSucc, u.2, v.2, ↓reduceDIte, Fin.eta]
  convert rfl

theorem vwIntSysRHS_castSucc {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ) (u : Fin (n * 2 ^ k)) :
    vwIntSysRHS nodes k P u.castSucc =
      @ite ℤ (vwEquiv n k u ∈ vwVRec P nodes ∧ vwIsSCCMin P u)
        (Classical.propDecidable _) 1 0 := by
  simp [vwIntSysRHS, u.2]

theorem vwIntSysRHS_last {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ) :
    vwIntSysRHS nodes k P (Fin.last _) = 0 := by
  simp [vwIntSysRHS]

/-- Every entry of `vwIntSysMat` and its Cramer column-updated matrix has absolute value `≤ D`. -/
theorem vwIntSysMat_entry_abs_le {n : ℕ} (nodes : List StarDAGNode) (k : ℕ)
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ)
    (D : ℕ) (hD : 1 ≤ D)
    (A_int : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ)
    (hA_bounds : ∀ u v, 0 ≤ A_int u v ∧ A_int u v ≤ (D : ℤ))
    (s_init : Fin n) (pathRoot : Fin k) :
    (∀ i j, |vwIntSysMat nodes k P D A_int s_init pathRoot i j| ≤ (D : ℤ)) ∧
    (∀ i j,
      |(vwIntSysMat nodes k P D A_int s_init pathRoot).updateCol
        (Fin.last (n * 2 ^ k)) (vwIntSysRHS nodes k P) i j| ≤ (D : ℤ)) := by
  classical
  have h1 : ∀ i j, |vwIntSysMat nodes k P D A_int s_init pathRoot i j| ≤ (D : ℤ) := by
    intro i j
    unfold vwIntSysMat
    dsimp only
    split_ifs with hi hj h0 hrec hmin
    all_goals try (norm_num; try omega)
    all_goals
      have hb := hA_bounds ⟨i.1, hi⟩ ⟨j.1, hj⟩
      rw [abs_le]; omega
  refine ⟨h1, fun i j => ?_⟩
  by_cases hjl : j = Fin.last (n * 2 ^ k)
  · subst hjl
    rw [Matrix.updateCol_self]
    unfold vwIntSysRHS
    dsimp only
    split_ifs <;> simp [hD]
  · rw [Matrix.updateCol_ne hjl]
    exact h1 i j

section ProductSystem

variable {n numAP : ℕ} [MeasurableSpace (Fin n)] [DiscreteMeasurableSpace (Fin n)]
variable (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool) (k : ℕ)

/-- **Invertibility (`det ≠ 0`)** of the `(N + 1) × (N + 1)` integer linear system `vwIntSysMat`. -/
theorem vwIntSysMat_det_ne_zero
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s)
    (D : ℕ) (hD : 0 < D)
    (A_int : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ)
    (hA : ∀ u v : Fin (n * 2 ^ k),
      (A_int u v : ℝ) =
        (D : ℝ) * vwProdMat M nodes stateVal k (vwEquiv n k u) (vwEquiv n k v))
    (s_init : Fin n) (pathRoot : Fin k) :
    (vwIntSysMat nodes k (vwProdMat M nodes stateVal k) D A_int s_init pathRoot).det ≠ 0 := by
  classical
  let P := vwProdMat M nodes stateVal k
  let z := vwProbVec M nodes k
  let N := n * 2 ^ k
  let e := vwEquiv n k
  let M_int := vwIntSysMat nodes k P D A_int s_init pathRoot
  let M_real : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := M_int.map (Int.castRingHom ℝ)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hPnn : ∀ a b, 0 ≤ P a b := vwProdMat_nonneg M nodes stateVal k
  -- Show M_real *ᵥ x = 0 → x = 0.
  suffices hker : ∀ x : Fin (N + 1) → ℝ, M_real *ᵥ x = 0 → x = 0 by
    intro hdet0
    have hreal0 : M_real.det = 0 := by
      have hmap := (Int.castRingHom ℝ).map_det M_int
      rw [hdet0, map_zero] at hmap
      exact hmap.symm
    obtain ⟨x, hxne, hxker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hreal0
    exact hxne (hker x hxker)
  intro x hx
  let xV : Fin n × (Fin k → Bool) → ℝ := fun u => x (Fin.castSucc (e.symm u))
  have hxV_eq : ∀ u : Fin N, x (Fin.castSucc u) = xV (e u) := fun u => by
    simp only [xV, e.symm_apply_apply]
  have hrow_sum : ∀ i : Fin (N + 1),
      ∑ j : Fin (N + 1), (M_int i j : ℝ) * x j = 0 := fun i => by
    simpa [M_real, Matrix.mulVec, dotProduct, Matrix.map_apply] using congrFun hx i
  -- Step 1: x vanishes on V_0.
  have hx_vZero : ∀ u : Fin N, e u ∈ vwVZero P nodes → x (Fin.castSucc u) = 0 := by
    intro u hu0
    have h0 := hrow_sum (Fin.castSucc u)
    rw [Fin.sum_univ_castSucc] at h0
    have hlast : M_int (Fin.castSucc u) (Fin.last N) = 0 :=
      vwIntSysMat_castSucc_last nodes k P D A_int s_init pathRoot u
    have hcast : ∀ v : Fin N,
        (M_int (Fin.castSucc u) (Fin.castSucc v) : ℝ) * x (Fin.castSucc v) =
          if u = v then x (Fin.castSucc u) else 0 := by
      intro v
      rw [show M_int u.castSucc v.castSucc = _ from
        vwIntSysMat_castSucc_castSucc nodes k P D A_int s_init pathRoot u v]
      simp only [show vwEquiv n k u = e u from rfl, hu0, ↓reduceIte]
      split_ifs with huv
      · subst huv; simp
      · simp
    rw [hlast, Int.cast_zero, zero_mul, add_zero, Finset.sum_congr rfl fun v _ => hcast v] at h0
    simpa using h0
  -- Step 2: x vanishes on every accepting recurrent SCC C ⊆ V_rec.
  have hx_vRec : ∀ u : Fin N, e u ∈ vwVRec P nodes → x (Fin.castSucc u) = 0 := by
    intro u₀ hu₀_rec
    let C := vwSCC P (e u₀)
    have hsing_iff := (vwIsSingular_iff_hasAccess_perronRoot_one hPnn
      (fun C' _ _ hC' => perronRoot_vwProdMat_submatrix_le_one M nodes stateVal k hvalid C' hC')
      (e u₀)).mp hu₀_rec.1
    have hacc_u₀ : Matrix.HasAccess P (e u₀) (e u₀) := hsing_iff.1
    have hperr1 : (P.submatrixClass C).perronRoot = 1 := hsing_iff.2
    have hcc_eq : C = P.communicatingClass (e u₀) := by
      ext v
      simp only [C, mem_vwSCC_iff, Matrix.mem_communicatingClass_iff,
        Matrix.communicates_def, vwReach_iff_eq_or_hasAccess hPnn]
      constructor
      · rintro ⟨rfl | h1, h2 | h2⟩
        · exact ⟨hacc_u₀, hacc_u₀⟩
        · exact ⟨hacc_u₀, hacc_u₀⟩
        · subst h2; exact ⟨hacc_u₀, hacc_u₀⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, Or.inr h2⟩
    have hcomm : Matrix.IsCommunicatingClass P C := by
      rw [hcc_eq]; exact Matrix.isCommunicatingClass_communicatingClass hPnn hacc_u₀
    have hirr : (P.submatrixClass C).IsIrreducible := Matrix.isIrreducible_submatrixClass hPnn hcomm
    have : Nonempty C := ⟨⟨e u₀, vwSCC_self P (e u₀)⟩⟩
    -- Find the unique minimum index u_min of C.
    let C_idx : Finset (Fin N) := Finset.univ.filter (fun v : Fin N => e v ∈ C)
    have hC_idx_ne : C_idx.Nonempty :=
      ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, vwSCC_self P _⟩⟩
    obtain ⟨u_min, hu_min_mem, hu_min_le⟩ := C_idx.exists_min_image (fun v : Fin N => v.1) hC_idx_ne
    have hu_min_C : e u_min ∈ C := (Finset.mem_filter.mp hu_min_mem).2
    have hC_eq_min : vwSCC P (e u_min) = C := vwSCC_eq_of_mem hu_min_C
    have hu_min_isMin : vwIsSCCMin P u_min := fun v hv => by
      rw [hC_eq_min] at hv
      exact hu_min_le v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    -- Every u ∈ C with u ≠ u_min satisfies ((1 - P|_C) *ᵥ x|_C) u = 0.
    let xC : C → ℝ := fun w => xV w.1
    have hrow_ne_min : ∀ w : C, w.1 ≠ e u_min →
        ((1 - P.submatrixClass C) *ᵥ xC) w = 0 := by
      intro w hw_ne
      let u : Fin N := e.symm w.1
      have heu : e u = w.1 := e.apply_symm_apply w.1
      have huC : e u ∈ C := heu.symm ▸ w.2
      have hu_rec : e u ∈ vwVRec P nodes :=
        ⟨(vwIsSingular_of_mem_vwSCC huC).mpr hu₀_rec.1,
          by rw [vwSCC_eq_of_mem huC]; exact hu₀_rec.2⟩
      have hu_notZero : e u ∉ vwVZero P nodes := fun hz => hz.1 hu_rec
      have hu_notMin : ¬ vwIsSCCMin P u := by
        intro hmin
        have hle1 : u.1 ≤ u_min.1 := hmin u_min (by rw [vwSCC_eq_of_mem huC]; exact hu_min_C)
        have hle2 : u_min.1 ≤ u.1 := hu_min_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huC⟩)
        have hu_eq : u = u_min := Fin.ext (le_antisymm hle1 hle2)
        exact hw_ne (heu ▸ congrArg e hu_eq)
      have h0 := hrow_sum (Fin.castSucc u)
      rw [Fin.sum_univ_castSucc] at h0
      have hlast : M_int (Fin.castSucc u) (Fin.last N) = 0 :=
        vwIntSysMat_castSucc_last nodes k P D A_int s_init pathRoot u
      rw [hlast, Int.cast_zero, zero_mul, add_zero] at h0
      have hterm : ∀ v : Fin N,
          (M_int (Fin.castSucc u) (Fin.castSucc v) : ℝ) * x (Fin.castSucc v) =
            (D : ℝ) * ((if u = v then x (Fin.castSucc v) else 0) -
              (if e v ∈ C then P (e u) (e v) * x (Fin.castSucc v) else 0)) := by
        intro v
        rw [show M_int u.castSucc v.castSucc = _ from
          vwIntSysMat_castSucc_castSucc nodes k P D A_int s_init pathRoot u v]
        simp only [show vwEquiv n k u = e u from rfl, show vwEquiv n k v = e v from rfl,
          hu_notZero, hu_rec, hu_notMin, ↓reduceIte, vwSCC_eq_of_mem huC, Int.cast_sub]
        split_ifs with huv hvC
        · simp [hA u v, P, e]; ring
        · simp
        · simp [hA u v, P, e]; ring
        · simp
      rw [Finset.sum_congr rfl fun v _ => hterm v, ← Finset.mul_sum] at h0
      have hinner := (mul_eq_zero.mp h0).resolve_left hDpos.ne'
      rw [Finset.sum_sub_distrib] at hinner
      have hfirst : ∑ v : Fin N, (if u = v then x (Fin.castSucc v) else 0) = xC w := by
        simp [xC, xV, u]
      have hsecond : ∑ v : Fin N, (if e v ∈ C then P (e u) (e v) * x (Fin.castSucc v) else 0) =
          ∑ w' : C, P w.1 w'.1 * xC w' := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (v : Fin N) _ => (⟨e v, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; exact ‹_›⟩ : C))
          (fun _ _ => Finset.mem_univ _)
          (fun v₁ _ v₂ _ h => e.injective (congrArg Subtype.val h))
          (fun w' _ => ⟨e.symm w'.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp [w'.2]⟩, Subtype.ext (e.apply_symm_apply w'.1)⟩)
          (fun v _ => by simp [heu, xC, hxV_eq v])
      rw [hfirst, hsecond] at hinner
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrixClass_apply] using hinner
    -- Dot with left Perron eigenvector y > 0 to recover the omitted equation at u_min.
    obtain ⟨y, hy_pos, hPy⟩ := exists_pos_perron_eigenvector hirr.transpose
    rw [perronRoot_transpose hirr, hperr1, one_smul] at hPy
    have hdot_zero : ∑ w : C, y w * ((1 - P.submatrixClass C) *ᵥ xC) w = 0 := by
      calc ∑ w : C, y w * ((1 - P.submatrixClass C) *ᵥ xC) w
          = ∑ w' : C, ((1 - P.submatrixClass C)ᵀ *ᵥ y) w' * xC w' := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ w' : C, 0 * xC w' := by
            refine Finset.sum_congr rfl fun w' _ => ?_
            have htr : (1 - P.submatrixClass C)ᵀ *ᵥ y = 0 := by
              rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec,
                hPy, sub_self]
            rw [congrFun htr w', Pi.zero_apply]
        _ = 0 := by simp
    have hrow_all : (P.submatrixClass C) *ᵥ xC = xC := by
      have hkerC : (1 - P.submatrixClass C) *ᵥ xC = 0 := by
        funext w
        by_cases hw : w.1 = e u_min
        · have hw_eq : w = ⟨e u_min, hu_min_C⟩ := Subtype.ext hw
          rw [hw_eq]
          have hsum_single : ∑ w' : C, y w' * ((1 - P.submatrixClass C) *ᵥ xC) w' =
              y ⟨e u_min, hu_min_C⟩ * ((1 - P.submatrixClass C) *ᵥ xC) ⟨e u_min, hu_min_C⟩ := by
            refine Finset.sum_eq_single (⟨e u_min, hu_min_C⟩ : C) ?_ (by simp)
            intro w' _ hne'
            rw [hrow_ne_min w' (fun h => hne' (Subtype.ext h)), mul_zero]
          rw [hsum_single] at hdot_zero
          exact (mul_eq_zero.mp hdot_zero).resolve_left (hy_pos _).ne'
        · exact hrow_ne_min w hw
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hkerC
      exact hkerC.symm
    -- By simplicity of Perron root 1, xC = c • zC.
    let zC : C → ℝ := fun w => z w.1
    have hzC_pos : ∀ w : C, 0 < zC w := fun w =>
      vwProbVec_pos_of_mem_vRec M nodes stateVal k hvalid hstate
        ⟨(vwIsSingular_of_mem_vwSCC w.2).mpr hu₀_rec.1,
          by rw [vwSCC_eq_of_mem w.2]; exact hu₀_rec.2⟩
    have hzC_fix : (P.submatrixClass C) *ᵥ zC = (1 : ℝ) • zC := by
      rw [one_smul]
      funext w
      exact ((vwProbVec_singular_invariance M nodes stateVal k hvalid hstate hu₀_rec.1).2.1
        w.1 w.2).symm
    obtain ⟨c, hxc⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hzC_pos hzC_fix
      (by simpa [one_smul] using hrow_all)
    -- Plug into the normalization row at u_min to force c = 0.
    have hu_min_rec : e u_min ∈ vwVRec P nodes :=
      ⟨(vwIsSingular_of_mem_vwSCC hu_min_C).mpr hu₀_rec.1, by rw [hC_eq_min]; exact hu₀_rec.2⟩
    have hu_min_notZero : e u_min ∉ vwVZero P nodes := fun hz => hz.1 hu_min_rec
    have hnorm0 := hrow_sum (Fin.castSucc u_min)
    rw [Fin.sum_univ_castSucc] at hnorm0
    have hlast_min : M_int (Fin.castSucc u_min) (Fin.last N) = 0 :=
      vwIntSysMat_castSucc_last nodes k P D A_int s_init pathRoot u_min
    rw [hlast_min, Int.cast_zero, zero_mul, add_zero] at hnorm0
    have hnorm_eq :
        ∑ v : Fin N, (M_int (Fin.castSucc u_min) (Fin.castSucc v) : ℝ) * x (Fin.castSucc v) =
        c * ∑ a : Fin k → Bool,
          (if ((e u_min).1, a) ∈ C then z ((e u_min).1, a) else 0) := by
      have hrew_v : ∀ v : Fin N,
          (M_int (Fin.castSucc u_min) (Fin.castSucc v) : ℝ) * x (Fin.castSucc v) =
            if (e v).1 = (e u_min).1 ∧ e v ∈ C then c * z (e v) else 0 := by
        intro v
        rw [show M_int u_min.castSucc v.castSucc = _ from
          vwIntSysMat_castSucc_castSucc nodes k P D A_int s_init pathRoot u_min v]
        simp only [show vwEquiv n k u_min = e u_min from rfl, show vwEquiv n k v = e v from rfl,
          hu_min_notZero, hu_min_rec, hu_min_isMin, hC_eq_min, ↓reduceIte]
        split_ifs with hcond
        · simp only [Int.cast_one, one_mul, hxV_eq v]
          have hc := congrFun hxc ⟨e v, hcond.2⟩
          simpa [xC, zC] using hc
        · simp
      rw [Finset.sum_congr rfl fun v _ => hrew_v v, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.mul_sum]
      refine Finset.sum_bij (fun (v : Fin N) _ => (e v).2)
        (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [← hv.1]; exact hv.2)
        (fun v₁ hv₁ v₂ hv₂ heq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          exact e.injective (Prod.ext (hv₁.1.trans hv₂.1.symm) heq))
        (fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          refine ⟨e.symm ((e u_min).1, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · simp
          · simpa using ha
          · simp)
        (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          congr 1; exact congrArg z (Prod.ext hv.1 rfl))
    rw [hnorm_eq] at hnorm0
    have hsum1 := (vwVRec_proj_bscc_and_sum_eq_one M nodes stateVal k hvalid hstate hu₀_rec).2
      (e u_min).1 ⟨(e u_min).2, hu_min_C⟩
    rw [hsum1, mul_one] at hnorm0
    subst hnorm0
    have hu₀_eq := congrFun hxc ⟨e u₀, vwSCC_self P (e u₀)⟩
    simpa [xC, hxV_eq u₀] using hu₀_eq
  -- Step 3: x vanishes on V_?.
  have hx_vUnknown : ∀ u : Fin N, e u ∈ vwVUnknown P nodes → x (Fin.castSucc u) = 0 := by
    let W := vwVUnknown P nodes
    have hW_scc : ∀ a ∈ W, ∀ b,
        Relation.ReflTransGen (fun p q => 0 < P p q) a b →
        Relation.ReflTransGen (fun p q => 0 < P p q) b a → b ∈ W := by
      intro a ha b hab hba
      have hbC : b ∈ vwSCC P a := ⟨hab, hba⟩
      have hbrec : b ∉ vwVRec P nodes := fun hr =>
        ha.1 ⟨(vwIsSingular_of_mem_vwSCC hbC).mp hr.1, by rw [← vwSCC_eq_of_mem hbC]; exact hr.2⟩
      refine ⟨hbrec, fun hz => ha.2 ⟨ha.1, ?_⟩⟩
      rcases hz.2 with hs | hno
      · exact Or.inl ((vwIsSingular_of_mem_vwSCC hbC).mp hs)
      · exact Or.inr fun ⟨v, hv, hav⟩ => hno ⟨v, hv, hba.trans hav⟩
    have hdet : ∀ a ∈ W,
        (@padSubmatrix _ ℝ _ _ _
          (fun v => Relation.ReflTransGen (fun p q => 0 < P p q) a v ∧
            Relation.ReflTransGen (fun p q => 0 < P p q) v a)
          (Classical.decPred _) (1 - P)).det ≠ 0 := by
      intro a ha h0
      have hmat :
          (@padSubmatrix _ ℝ _ _ _
            (fun v => Relation.ReflTransGen (fun p q => 0 < P p q) a v ∧
              Relation.ReflTransGen (fun p q => 0 < P p q) v a)
            (Classical.decPred _) (1 - P)) =
          (@padSubmatrix _ ℝ _ _ _ (fun v => v ∈ vwSCC P a) (Classical.decPred _) (1 - P)) := by
        ext i j
        have hstep : vwStep P = (fun p q => 0 < P p q) := rfl
        simp only [padSubmatrix_apply, mem_vwSCC_iff, vwReach_iff, hstep]
        convert rfl
      rw [hmat] at h0
      exact ha.2 ⟨ha.1, Or.inl h0⟩
    have hfix : ∀ a ∈ W, xV a = ∑ b ∈ Finset.univ.filter (· ∈ W), P a b * xV b := by
      intro a ha
      let u : Fin N := e.symm a
      have heu : e u = a := e.apply_symm_apply a
      have hu_notRec : e u ∉ vwVRec P nodes := heu.symm ▸ ha.1
      have hu_notZero : e u ∉ vwVZero P nodes := heu.symm ▸ ha.2
      have h0 := hrow_sum (Fin.castSucc u)
      rw [Fin.sum_univ_castSucc] at h0
      have hlast : M_int (Fin.castSucc u) (Fin.last N) = 0 :=
        vwIntSysMat_castSucc_last nodes k P D A_int s_init pathRoot u
      rw [hlast, Int.cast_zero, zero_mul, add_zero] at h0
      have hterm : ∀ v : Fin N,
          (M_int (Fin.castSucc u) (Fin.castSucc v) : ℝ) * x (Fin.castSucc v) =
            (D : ℝ) * ((if u = v then x (Fin.castSucc v) else 0) - P a (e v) * xV (e v)) := by
        intro v
        rw [show M_int u.castSucc v.castSucc = _ from
          vwIntSysMat_castSucc_castSucc nodes k P D A_int s_init pathRoot u v]
        simp only [show vwEquiv n k u = e u from rfl,
          hu_notZero, hu_notRec, ↓reduceIte, Int.cast_sub]
        split_ifs <;> (simp [hA u v, P, e, heu, hxV_eq v]; ring)
      rw [Finset.sum_congr rfl fun v _ => hterm v, ← Finset.mul_sum] at h0
      have hinner := (mul_eq_zero.mp h0).resolve_left hDpos.ne'
      rw [Finset.sum_sub_distrib, sub_eq_zero] at hinner
      have hfirst : ∑ v : Fin N, (if u = v then x (Fin.castSucc v) else 0) = xV a := by
        simp [xV, u]
      rw [hfirst] at hinner
      rw [hinner]
      have hsum_all : ∑ v : Fin N, P a (e v) * xV (e v) =
          ∑ b : Fin n × (Fin k → Bool), P a b * xV b :=
        Equiv.sum_comp e (fun b => P a b * xV b)
      rw [hsum_all]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hbW => ?_
      have hb_zero : xV b = 0 := by
        by_cases hbr : b ∈ vwVRec P nodes
        · simpa [xV] using hx_vRec (e.symm b) (by simpa using hbr)
        · by_cases hbz : b ∈ vwVZero P nodes
          · simpa [xV] using hx_vZero (e.symm b) (by simpa using hbz)
          · exact False.elim (hbW (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbr, hbz⟩))
      simp [hb_zero]
    intro u huW
    rw [hxV_eq u]
    exact mulVec_eq_zero_of_no_singular_scc P hPnn W hW_scc hdet xV hfix (e u) huW
  -- Step 4: Every entry x i = 0 (including Fin.last N).
  have hx_lt : ∀ u : Fin N, x (Fin.castSucc u) = 0 := by
    intro u
    by_cases h0 : e u ∈ vwVZero P nodes
    · exact hx_vZero u h0
    · by_cases hr : e u ∈ vwVRec P nodes
      · exact hx_vRec u hr
      · exact hx_vUnknown u ⟨hr, h0⟩
  funext i
  refine Fin.lastCases ?_ hx_lt i
  have hlast := hrow_sum (Fin.last N)
  rw [Fin.sum_univ_castSucc] at hlast
  have hcast0 : ∑ v : Fin N, (M_int (Fin.last N) (Fin.castSucc v) : ℝ) * x (Fin.castSucc v) = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [hx_lt v, mul_zero]
  have hdiag : M_int (Fin.last N) (Fin.last N) = 1 :=
    vwIntSysMat_last_last nodes k P D A_int s_init pathRoot
  rw [hcast0, zero_add, hdiag, Int.cast_one, one_mul] at hlast
  exact hlast

/-- **Cramer's Rule for `PCTL*(◇,□)`**: the Cramer ratio of `vwIntSysMat` equals the exact path
satisfaction probability `M.prob s_init {π | (unfoldPath nodes pathRoot.1).Sat M π}`. -/
theorem vwIntSysMat_cramer_prob
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s)
    (D : ℕ) (hD : 0 < D)
    (A_int : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ)
    (hA : ∀ u v : Fin (n * 2 ^ k),
      (A_int u v : ℝ) =
        (D : ℝ) * vwProdMat M nodes stateVal k (vwEquiv n k u) (vwEquiv n k v))
    (s_init : Fin n) (pathRoot : Fin k)
    (hpath : (nodes.getD pathRoot.1 (.stateAtom 0)).isState = false) :
    (((vwIntSysMat nodes k (vwProdMat M nodes stateVal k) D A_int s_init pathRoot).updateCol
        (Fin.last (n * 2 ^ k)) (vwIntSysRHS nodes k (vwProdMat M nodes stateVal k))).det : ℝ) =
      ((vwIntSysMat nodes k (vwProdMat M nodes stateVal k) D A_int s_init pathRoot).det : ℝ) *
        M.prob s_init {π | (PCTLStarDAG.unfoldPath nodes pathRoot.1).Sat M π} := by
  classical
  let P := vwProdMat M nodes stateVal k
  let z := vwProbVec M nodes k
  let N := n * 2 ^ k
  let e := vwEquiv n k
  let M_int := vwIntSysMat nodes k P D A_int s_init pathRoot
  let b_int := vwIntSysRHS nodes k P
  let M_real : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := M_int.map (Int.castRingHom ℝ)
  let b_real : Fin (N + 1) → ℝ := fun i => (b_int i : ℝ)
  let p_val : ℝ := M.prob s_init {π | (PCTLStarDAG.unfoldPath nodes pathRoot.1).Sat M π}
  let z_ext : Fin (N + 1) → ℝ := fun i =>
    if hi : i.1 < N then z (e ⟨i.1, hi⟩) else p_val
  -- Verify M_real *ᵥ z_ext = b_real row by row.
  have hsol : M_real *ᵥ z_ext = b_real := by
    funext i
    simp only [M_real, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
    refine Fin.lastCases ?_ (fun u => ?_) i
    · rw [Fin.sum_univ_castSucc]
      have hlast : M_int (Fin.last N) (Fin.last N) = 1 :=
        vwIntSysMat_last_last nodes k P D A_int s_init pathRoot
      have hb_last : b_real (Fin.last N) = 0 := by
        change (vwIntSysRHS nodes k P (Fin.last _) : ℝ) = 0
        rw [vwIntSysRHS_last, Int.cast_zero]
      have hz_last : z_ext (Fin.last N) = p_val := by simp [z_ext]
      rw [hlast, hb_last, hz_last, Int.cast_one, one_mul]
      have hsum_neg :
          ∑ v : Fin N, (M_int (Fin.last N) (Fin.castSucc v) : ℝ) * z_ext (Fin.castSucc v) =
            -p_val := by
        have hterm : ∀ v : Fin N,
            (M_int (Fin.last N) (Fin.castSucc v) : ℝ) * z_ext (Fin.castSucc v) =
              -(if (e v).1 = s_init ∧ (e v).2 pathRoot = true then z (e v) else 0) := by
          intro v
          rw [show M_int (Fin.last N) v.castSucc = _ from
            vwIntSysMat_last_castSucc nodes k P D A_int s_init pathRoot v]
          simp only [show vwEquiv n k v = e v from rfl, z_ext, Fin.val_castSucc, v.2, ↓reduceDIte]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_neg_distrib]
        congr 1
        rw [Equiv.sum_comp e (fun w => if w.1 = s_init ∧ w.2 pathRoot = true then z w else 0),
          Fintype.sum_prod_type]
        have hs_eq :
            ∑ s : Fin n, ∑ a : Fin k → Bool,
                (if s = s_init ∧ a pathRoot = true then z (s, a) else 0) =
              ∑ a : Fin k → Bool, if a pathRoot = true then z (s_init, a) else 0 := by
          rw [Finset.sum_eq_single s_init]
          · refine Finset.sum_congr rfl fun a _ => by simp
          · intro s _ hs
            exact Finset.sum_eq_zero fun a _ => by simp [hs]
          · simp
        rw [hs_eq]
        exact (prob_unfoldPath_eq_sum_vwProbVec M nodes k pathRoot hpath s_init).symm
      rw [hsum_neg, neg_add_cancel]
    · rw [Fin.sum_univ_castSucc]
      have hlast : M_int (Fin.castSucc u) (Fin.last N) = 0 :=
        vwIntSysMat_castSucc_last nodes k P D A_int s_init pathRoot u
      rw [hlast, Int.cast_zero, zero_mul, add_zero]
      by_cases hu0 : e u ∈ vwVZero P nodes
      · have hnotRec : e u ∉ vwVRec P nodes := hu0.1
        have hb0 : b_real (Fin.castSucc u) = 0 := by
          simp [b_real, b_int, vwIntSysRHS_castSucc, show vwEquiv n k u = e u from rfl, hnotRec]
        have hterm : ∀ v : Fin N,
            (M_int (Fin.castSucc u) (Fin.castSucc v) : ℝ) * z_ext (Fin.castSucc v) =
              if u = v then z (e u) else 0 := by
          intro v
          rw [show M_int u.castSucc v.castSucc = _ from
            vwIntSysMat_castSucc_castSucc nodes k P D A_int s_init pathRoot u v]
          simp only [show vwEquiv n k u = e u from rfl, hu0, ↓reduceIte,
            z_ext, Fin.val_castSucc, v.2, ↓reduceDIte]
          split_ifs with huv
          · subst huv; simp
          · simp
        rw [hb0, Finset.sum_congr rfl fun v _ => hterm v]
        simpa using vwProbVec_eq_zero_of_mem_vZero M nodes stateVal k hvalid hstate hu0
      · by_cases hurec : e u ∈ vwVRec P nodes
        · by_cases hmin : vwIsSCCMin P u
          · have hb1 : b_real (Fin.castSucc u) = 1 := by
              simp [b_real, b_int, vwIntSysRHS_castSucc, show vwEquiv n k u = e u from rfl,
                hurec, hmin]
            rw [hb1]
            let C := vwSCC P (e u)
            have hterm : ∀ v : Fin N,
                (M_int (Fin.castSucc u) (Fin.castSucc v) : ℝ) * z_ext (Fin.castSucc v) =
                  if (e v).1 = (e u).1 ∧ e v ∈ C then z (e v) else 0 := by
              intro v
              rw [show M_int u.castSucc v.castSucc = _ from
                vwIntSysMat_castSucc_castSucc nodes k P D A_int s_init pathRoot u v]
              simp only [show vwEquiv n k u = e u from rfl, show vwEquiv n k v = e v from rfl,
                hu0, hurec, hmin, ↓reduceIte, z_ext, Fin.val_castSucc, v.2, ↓reduceDIte, C]
              split_ifs <;> simp
            rw [Finset.sum_congr rfl fun v _ => hterm v,
              Equiv.sum_comp e (fun w => if w.1 = (e u).1 ∧ w ∈ C then z w else 0),
              Fintype.sum_prod_type]
            have hs_eq :
                ∑ s : Fin n, ∑ a : Fin k → Bool,
                    (if s = (e u).1 ∧ (s, a) ∈ C then z (s, a) else 0) =
                  ∑ a : Fin k → Bool, if ((e u).1, a) ∈ C then z ((e u).1, a) else 0 := by
              rw [Finset.sum_eq_single (e u).1]
              · refine Finset.sum_congr rfl fun a _ => by simp
              · intro s _ hs; exact Finset.sum_eq_zero fun a _ => by simp [hs]
              · simp
            rw [hs_eq]
            exact (vwVRec_proj_bscc_and_sum_eq_one M nodes stateVal k hvalid hstate hurec).2
              (e u).1 ⟨(e u).2, vwSCC_self P (e u)⟩
          · have hb0 : b_real (Fin.castSucc u) = 0 := by
              simp [b_real, b_int, vwIntSysRHS_castSucc, show vwEquiv n k u = e u from rfl,
                hurec, hmin]
            rw [hb0]
            let C := vwSCC P (e u)
            have hterm : ∀ v : Fin N,
                (M_int (Fin.castSucc u) (Fin.castSucc v) : ℝ) * z_ext (Fin.castSucc v) =
                  (D : ℝ) * ((if u = v then z (e v) else 0) -
                    if e v ∈ C then P (e u) (e v) * z (e v) else 0) := by
              intro v
              rw [show M_int u.castSucc v.castSucc = _ from
                vwIntSysMat_castSucc_castSucc nodes k P D A_int s_init pathRoot u v]
              simp only [show vwEquiv n k u = e u from rfl, show vwEquiv n k v = e v from rfl,
                hu0, hurec, hmin, ↓reduceIte, z_ext, Fin.val_castSucc, v.2, ↓reduceDIte, C,
                Int.cast_sub]
              split_ifs
              · simp [hA u v, P, e]; ring
              · simp
              · simp [hA u v, P, e]; ring
              · simp
            rw [Finset.sum_congr rfl fun v _ => hterm v, ← Finset.mul_sum, Finset.sum_sub_distrib]
            have h1 : ∑ v : Fin N, (if u = v then z (e v) else 0) = z (e u) := by simp
            have h2 : ∑ v : Fin N, (if e v ∈ C then P (e u) (e v) * z (e v) else 0) =
                ∑ w : C, P (e u) w.1 * z w.1 := by
              rw [Equiv.sum_comp e (fun w => if w ∈ C then P (e u) w * z w else 0),
                ← Finset.sum_filter]
              exact Finset.sum_subtype (p := (· ∈ C)) (Finset.univ.filter (· ∈ C))
                (fun _ => by simp) (fun w => P (e u) w * z w)
            have hinv : z (e u) = ∑ w : C, P (e u) w.1 * z w.1 :=
              (vwProbVec_singular_invariance M nodes stateVal k hvalid hstate hurec.1).2.1
              (e u) (vwSCC_self P (e u))
            rw [h1, h2, ← hinv, sub_self, mul_zero]
        · have hb0 : b_real (Fin.castSucc u) = 0 := by
            simp [b_real, b_int, vwIntSysRHS_castSucc, show vwEquiv n k u = e u from rfl, hurec]
          rw [hb0]
          have hterm : ∀ v : Fin N,
              (M_int (Fin.castSucc u) (Fin.castSucc v) : ℝ) * z_ext (Fin.castSucc v) =
                (D : ℝ) * ((if u = v then z (e v) else 0) - P (e u) (e v) * z (e v)) := by
            intro v
            rw [show M_int u.castSucc v.castSucc = _ from
              vwIntSysMat_castSucc_castSucc nodes k P D A_int s_init pathRoot u v]
            simp only [show vwEquiv n k u = e u from rfl, show vwEquiv n k v = e v from rfl,
              hu0, hurec, ↓reduceIte, z_ext, Fin.val_castSucc, v.2, ↓reduceDIte,
              Int.cast_sub, hA u v, P, e]
            split_ifs <;> simp <;> ring
          rw [Finset.sum_congr rfl fun v _ => hterm v, ← Finset.mul_sum, Finset.sum_sub_distrib]
          have h1 : ∑ v : Fin N, (if u = v then z (e v) else 0) = z (e u) := by simp
          have h2 : ∑ v : Fin N, P (e u) (e v) * z (e v) = z (e u) := by
            rw [Equiv.sum_comp e (fun w => P (e u) w * z w)]
            exact congrFun (vwProdMat_mulVec_vwProbVec M nodes stateVal k hvalid hstate) (e u)
          rw [h1, h2, sub_self, mul_zero]
  -- Apply Cramer's rule and invertibility of M_real.
  have hmap_det : ((M_int.det : ℤ) : ℝ) = M_real.det :=
    (Int.castRingHom ℝ).map_det M_int
  have hdet_ne : M_real.det ≠ 0 := by
    rw [← hmap_det]
    exact Int.cast_ne_zero.mpr
      (vwIntSysMat_det_ne_zero M nodes stateVal k hvalid hstate D hD A_int hA s_init pathRoot)
  have hcramer_vec : M_real.cramer b_real = M_real.det • z_ext := by
    have hmul : M_real *ᵥ (M_real.cramer b_real - M_real.det • z_ext) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_cramer, Matrix.mulVec_smul, hsol, sub_self]
    have hzero : M_real.det • (M_real.cramer b_real - M_real.det • z_ext) = 0 := by
      have h1 : M_real.adjugate *ᵥ (M_real *ᵥ (M_real.cramer b_real - M_real.det • z_ext)) =
          M_real.det • (M_real.cramer b_real - M_real.det • z_ext) := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hmul, Matrix.mulVec_zero] at h1
      exact h1.symm
    have hdiff0 := (smul_eq_zero.mp hzero).resolve_left hdet_ne
    exact sub_eq_zero.mp hdiff0
  have hlast := congrFun hcramer_vec (Fin.last N)
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hlast
  have hz_last : z_ext (Fin.last N) = p_val := by simp [z_ext]
  rw [hz_last] at hlast
  have hmap_upd :
      (((M_int.updateCol (Fin.last N) b_int).det : ℤ) : ℝ) =
        (M_real.updateCol (Fin.last N) b_real).det := by
    have h1 : (((M_int.updateCol (Fin.last N) b_int).det : ℤ) : ℝ) =
        ((M_int.updateCol (Fin.last N) b_int).map (Int.castRingHom ℝ)).det :=
      (Int.castRingHom ℝ).map_det (M_int.updateCol (Fin.last N) b_int)
    rw [h1]
    congr 1
    ext r c
    by_cases hc : c = Fin.last N
    · subst hc; simp [M_real, b_real]
    · simp [M_real, hc]
  rw [hmap_upd, hmap_det]
  exact hlast

end ProductSystem

end Papers.arxiv_2306_05806
