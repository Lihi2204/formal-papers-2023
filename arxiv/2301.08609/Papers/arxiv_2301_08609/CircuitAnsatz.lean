module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Approximate Quantum Compiling for Quantum Simulation: A Tensor Network
   based approach", arXiv:2301.08609, https://arxiv.org/abs/2301.08609, DOI:
   https://doi.org/10.1145/3731251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08609.Defs
public import Papers.arxiv_2301_08609.Trotter
public import Papers.arxiv_2301_08609.MPS
public import Papers.arxiv_2301_08609.TwoSiteSynthesis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brickwork vs. staircase circuits, Trotter initialization, and Algorithm 1 (§1, §3, App. A)

This module formalizes the brickwork vs. staircase CNOT layouts and parameter counts (Fig. 1,
Fig. 7–8, `main.tex:57–65, 170–175, 274–284`), exact Trotter-inspired circuit initialization of
the brickwork ansatz (§3, `main.tex:166–175`), parallel circuit-depth separation (§1,
`main.tex:51, 60–65`), and the Algorithm 1 (`AQCtensor`, `main.tex:179–188`) error bound of
Robertson, Akhriev, Vala, and Zhuk (`arXiv:2301.08609`).

## Main results

* **Brickwork layout & parameter counts (Eq. (12), Fig. 8 `main.tex:173`)**:
  `length_brickworkCnotLayout`, `paramCount_brickwork`, and `paramCount_brickwork_fig8`
  (`= 108` at `n = 4, l = 2`).
* **Exact Trotter brickwork initialization (Fig. 8 `main.tex:170–175`)**:
  `exists_trotter_init_brickwork` realizes `(U_trott(dt))^l` up to a global phase `exp(i Φ)`
  for every `m ≥ 1, l ≥ 1, p, dt`, and `trotter_init_fidelity_eq_one` proves unit fidelity.
* **Parallel circuit-depth separation (§1 `main.tex:51, 60–65`)**: `circuitDepth_append_le`,
  `circuitDepth_brickwork_blocks_le` (`≤ 3(2l + 1)`), `circuitDepth_brickwork_le`
  (`≤ 1 + 3(2l + 1)`, constant in `n`), `circuitDepth_staircase_blocks_ge` (`≥ n - 1`),
  `circuitDepth_staircase_ge`, and `depth_separation_brickwork_vs_staircase` (`n = 100, l = 1`).
* **Algorithm 1 (`AQCtensor`, `main.tex:179–188`)**: `aqcTensorOutput_error_bound`.
-/

public section

namespace Papers.arxiv_2301_08609

open Matrix Finset Cslib.Quantum NormedSpace

/-! ### Brickwork layout counts and parameter-composition helpers (Eq. (12), Fig. 8) -/

/-- Each 3-CNOT triplet has length `3`. -/
theorem length_cnotTripletSpecs {n : ℕ} (i : ℕ) (hi : i + 1 < n) :
    (cnotTripletSpecs i hi).length = 3 := by
  rw [cnotTripletSpecs_eq]; rfl

/-- An even brickwork layer on `2m` qubits has `3m` CNOT blocks. -/
theorem length_brickworkEvenLayerSpecs (m : ℕ) :
    (brickworkEvenLayerSpecs m).length = 3 * m := by
  rw [brickworkEvenLayerSpecs_eq, List.length_flatMap]
  have hmap : (List.finRange m).map
      (fun j => (cnotTripletSpecs (n := 2 * m) (2 * j.1) (by omega)).length) =
      List.replicate m 3 := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [length_cnotTripletSpecs]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

/-- An odd brickwork layer on `2m` qubits has `3(m - 1)` CNOT blocks. -/
theorem length_brickworkOddLayerSpecs (m : ℕ) :
    (brickworkOddLayerSpecs m).length = 3 * (m - 1) := by
  rw [brickworkOddLayerSpecs_eq, List.length_flatMap]
  have hmap : (List.finRange (m - 1)).map
      (fun j => (cnotTripletSpecs (n := 2 * m) (2 * j.1 + 1) (by omega)).length) =
      List.replicate (m - 1) 3 := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp [length_cnotTripletSpecs]
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]

/-- Total CNOT block count of the `l`-layer brickwork layout on `2m` qubits:
`3 ((l + 1) m + l (m - 1))` (Fig. 8 `main.tex:173`). -/
theorem length_brickworkCnotLayout (m l : ℕ) :
    (brickworkCnotLayout m l).length = 3 * ((l + 1) * m + l * (m - 1)) := by
  induction l with
  | zero =>
    simp [brickworkCnotLayout_zero, length_brickworkEvenLayerSpecs]
  | succ l ih =>
    simp only [brickworkCnotLayout_succ, List.length_append, ih,
      length_brickworkOddLayerSpecs, length_brickworkEvenLayerSpecs]
    ring

/-- Free parameter count of the `l`-layer brickwork ansatz on `2m` qubits:
`6m + 12 ((l + 1) m + l (m - 1))` (Eq. (12), Fig. 8 caption `main.tex:173`). -/
theorem paramCount_brickwork (m l : ℕ) :
    paramCount (2 * m) (brickworkCnotLayout m l) =
      6 * m + 12 * ((l + 1) * m + l * (m - 1)) := by
  rw [paramCount_eq, length_brickworkCnotLayout]
  ring

/-- Figure 8 benchmark parameter count (`main.tex:173`):
for `n = 4` qubits (`m = 2`) and `l = 2` layers (`b = 3` CNOT blocks per two-qubit gate),
the parameterized brickwork circuit has exactly `108` free parameters. -/
theorem paramCount_brickwork_fig8 :
    paramCount 4 (brickworkCnotLayout 2 2) = 108 := by
  exact paramCount_brickwork 2 2

private noncomputable def placedOfSpec {n : ℕ} (s : CnotSpec n) (a : Fin 4 → ℝ) : PlacedGate n :=
  placedCnotBlock s.ctrl s.tgt s.hne a

private noncomputable def cnotBlocks {n : ℕ} (ct : List (CnotSpec n))
    (blockAngles : Fin ct.length → Fin 4 → ℝ) : Circuit n :=
  (List.finRange ct.length).map fun i => placedOfSpec (ct.get i) (blockAngles i)

private theorem cnotBlocks_congr {n : ℕ} {ct1 ct2 : List (CnotSpec n)} (h : ct1 = ct2)
    (a : Fin ct1.length → Fin 4 → ℝ) :
    cnotBlocks ct1 a = cnotBlocks ct2 (fun i => a ⟨i.1, h ▸ i.2⟩) := by
  subst h; rfl

private theorem exists_blockAngles_congr {n : ℕ} {ct1 ct2 : List (CnotSpec n)} (h : ct1 = ct2)
    {C : Circuit n} (hC : ∃ a : Fin ct1.length → Fin 4 → ℝ, cnotBlocks ct1 a = C) :
    ∃ a : Fin ct2.length → Fin 4 → ℝ, cnotBlocks ct2 a = C := by
  subst h; exact hC

private theorem cnotBlocks_append_split {n : ℕ} (ct1 ct2 : List (CnotSpec n))
    (a : Fin (ct1 ++ ct2).length → Fin 4 → ℝ) :
    cnotBlocks (ct1 ++ ct2) a =
      cnotBlocks ct1 (fun i => a ⟨i.1, by rw [List.length_append]; omega⟩) ++
        cnotBlocks ct2 (fun i => a ⟨ct1.length + i.1, by rw [List.length_append]; omega⟩) := by
  refine List.ext_getElem (by simp [cnotBlocks]) fun k hk1 hk2 => ?_
  simp only [cnotBlocks, List.getElem_map, List.getElem_finRange, List.getElem_append,
    List.length_map, List.length_finRange, List.get_eq_getElem, Fin.val_cast]
  split_ifs with hlt
  · rfl
  · congr 2
    ext; dsimp; omega

private theorem exists_blockAngles_append {n : ℕ} (ct1 ct2 : List (CnotSpec n))
    {C1 C2 : Circuit n}
    (h1 : ∃ a1 : Fin ct1.length → Fin 4 → ℝ, cnotBlocks ct1 a1 = C1)
    (h2 : ∃ a2 : Fin ct2.length → Fin 4 → ℝ, cnotBlocks ct2 a2 = C2) :
    ∃ a : Fin (ct1 ++ ct2).length → Fin 4 → ℝ, cnotBlocks (ct1 ++ ct2) a = C1 ++ C2 := by
  rcases h1 with ⟨a1, rfl⟩
  rcases h2 with ⟨a2, rfl⟩
  refine ⟨fun i =>
    if h : i.1 < ct1.length then a1 ⟨i.1, h⟩
    else a2 ⟨i.1 - ct1.length, by
      have hi : i.1 < ct1.length + ct2.length := by simpa [List.length_append] using i.2
      omega⟩, ?_⟩
  rw [cnotBlocks_append_split]
  congr 1
  · refine congr_arg (cnotBlocks ct1) ?_
    funext i; simp [i.2]
  · refine congr_arg (cnotBlocks ct2) ?_
    funext i
    have hnot : ¬(ct1.length + i.1 < ct1.length) := by omega
    simp [hnot]

private theorem exists_blockAngles_flatMap {n : ℕ} {α : Type*} (l : List α)
    (f : α → List (CnotSpec n)) (g : α → Circuit n)
    (h : ∀ x ∈ l, ∃ a : Fin (f x).length → Fin 4 → ℝ, cnotBlocks (f x) a = g x) :
    ∃ a : Fin (l.flatMap f).length → Fin 4 → ℝ,
      cnotBlocks (l.flatMap f) a = l.flatMap g := by
  induction l with
  | nil => exact ⟨fun i => Fin.elim0 i, rfl⟩
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact exists_blockAngles_append (f x) (xs.flatMap f)
      (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem exists_blockAngles_cnotTriplet {n : ℕ} (i : ℕ) (hi : i + 1 < n)
    (a0 a1 a2 : Fin 4 → ℝ) :
    let q0 : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
    let q1 : Fin n := ⟨i + 1, hi⟩
    have h01 : q0 ≠ q1 := by simp [q0, q1, Fin.ext_iff]
    ∃ a : Fin (cnotTripletSpecs (n := n) i hi).length → Fin 4 → ℝ,
      cnotBlocks (cnotTripletSpecs (n := n) i hi) a =
        [placedCnotBlock q1 q0 h01.symm a0,
         placedCnotBlock q0 q1 h01 a1,
         placedCnotBlock q1 q0 h01.symm a2] := by
  intro q0 q1 h01
  refine ⟨fun idx => if idx.1 = 0 then a0 else if idx.1 = 1 then a1 else a2, ?_⟩
  refine List.ext_getElem (by simp [cnotBlocks, length_cnotTripletSpecs]) fun k hk1 hk2 => ?_
  have hk3 : k < 3 := by simpa using hk2
  interval_cases k <;>
    simp [cnotBlocks, placedOfSpec, cnotTripletSpecs_eq, List.get_eq_getElem, q0, q1]

/-! ### Exact Trotter initialization of the brickwork ansatz (Fig. 8, §3) -/

private theorem initEulerLayer_zero_matrix (n : ℕ) :
    Circuit.matrix (initEulerLayer n (fun _ _ => 0)) = 1 := by
  rw [initEulerLayer_eq]
  have h1 : ∀ l : List (Fin n),
      Circuit.matrix (l.map fun j =>
        (⟨1, eulerSingleQubit 0 0 0, singleWire j⟩ : PlacedGate n)) = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, Circuit.matrix_cons, ih, one_mul]
      simp [PlacedGate.matrix, eulerSingleQubit_zero]
  exact h1 (List.finRange n)

private theorem fieldHalf_commute {L : ℕ} (p : XYZParams L) (dt : ℝ) {q1 q2 : Fin L}
    (hq : q1 ≠ q2) :
    Commute (fieldHalfUnitary p q1 dt) (fieldHalfUnitary p q2 dt) := by
  rw [fieldHalfUnitary_eq_place_rotZ, fieldHalfUnitary_eq_place_rotZ,
    place_rotZGate_eq_siteOp, place_rotZGate_eq_siteOp]
  exact siteOp_commute_of_ne L hq _ _

private theorem twoSiteUnitary_commute_rotZ {L : ℕ} (p : XYZParams L) (i : Fin (L - 1))
    (q : Fin L) (hq0 : q.1 ≠ i.1) (hq1 : q.1 ≠ i.1 + 1) (s θ : ℝ) :
    Commute (place (singleWire q) (rotZGate θ) : Matrix (Fin L → Bool) (Fin L → Bool) ℂ)
      (twoSiteUnitary p i s) := by
  have hi1 : i.1 + 1 < L := by omega
  rw [place_rotZGate_eq_siteOp, rotZMatrix_eq_exp, siteOp_exp, twoSiteUnitary_eq]
  have hsm : siteOp L q (-(Complex.I * (θ : ℂ)) • spinZ) =
      -(Complex.I * (θ : ℂ)) • siteOp L q spinZ := by
    ext y x; simp only [siteOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
  rw [hsm]
  have hc : Commute (-(Complex.I * (θ : ℂ)) • siteOp L q spinZ)
      ((Complex.I * (s : ℂ)) • twoSiteTerm p i) := by
    rw [twoSiteTerm_eq p i hi1]
    have h0 : q ≠ ⟨i.1, Nat.lt_of_succ_lt hi1⟩ := by simp [Fin.ext_iff]; omega
    have h1 : q ≠ ⟨i.1 + 1, hi1⟩ := by simp [Fin.ext_iff]; omega
    have hp : ∀ M : Matrix Bool Bool ℂ,
        Commute (siteOp L q spinZ)
          (siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ M * siteOp L ⟨i.1 + 1, hi1⟩ M) := fun M =>
      (siteOp_commute_of_ne L h0 spinZ M).mul_right (siteOp_commute_of_ne L h1 spinZ M)
    refine ((Commute.add_right (Commute.add_right ((hp spinX).smul_right _)
      ((hp spinY).smul_right _)) ((hp spinZ).smul_right _)).smul_left _).smul_right _
  exact hc.exp_right.exp_left

private theorem twoSiteUnitary_commute_fieldHalf_of_not_mem {L : ℕ} (p : XYZParams L)
    (i : Fin (L - 1)) (q : Fin L) (hq0 : q.1 ≠ i.1) (hq1 : q.1 ≠ i.1 + 1) (s dt : ℝ) :
    Commute (twoSiteUnitary p i s) (fieldHalfUnitary p q dt) := by
  rw [fieldHalfUnitary_eq_place_rotZ]
  exact (twoSiteUnitary_commute_rotZ p i q hq0 hq1 s (p.field q * (dt / 2))).symm

private theorem foldr_fieldHalf_split {m : ℕ} (hm : 1 ≤ m) (p : XYZParams (2 * m)) (dt : ℝ) :
    let Fbdy := fieldHalfUnitary p ⟨0, by omega⟩ dt * fieldHalfUnitary p ⟨2 * m - 1, by omega⟩ dt
    let Fint := (List.finRange (m - 1)).foldr
      (fun j acc =>
        (fieldHalfUnitary p ⟨2 * j.1 + 1, by omega⟩ dt *
          fieldHalfUnitary p ⟨2 * j.1 + 2, by omega⟩ dt) * acc) 1
    trotterFieldHalf p dt = Fbdy * Fint := by
  intro Fbdy Fint
  have hcomm_fin : ∀ (l : List (Fin (2 * m))), l.Nodup →
      l.foldr (fun j acc => fieldHalfUnitary p j dt * acc) 1 =
        NormedSpace.exp (∑ j ∈ l.toFinset,
          -(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field j : ℂ)) • siteOp (2 * m) j spinZ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, List.toFinset_cons]
      rw [ih hl.2, fieldHalfUnitary_eq, Finset.sum_insert (by simpa using hl.1)]
      refine (Matrix.exp_add_of_commute _ _ ?_).symm
      refine Commute.sum_right _ _ _ fun b hb => ?_
      have hab : a ≠ b := fun h => hl.1 (h ▸ List.mem_toFinset.mp hb)
      exact ((siteOp_commute_of_ne (2 * m) hab spinZ spinZ).smul_left _).smul_right _
  have hFbdy : Fbdy = NormedSpace.exp
      ((-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field ⟨0, by omega⟩ : ℂ)) •
          siteOp (2 * m) ⟨0, by omega⟩ spinZ) +
        (-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field ⟨2 * m - 1, by omega⟩ : ℂ)) •
          siteOp (2 * m) ⟨2 * m - 1, by omega⟩ spinZ)) := by
    simp only [Fbdy, fieldHalfUnitary_eq]
    have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * m - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    exact (Matrix.exp_add_of_commute _ _
      (((siteOp_commute_of_ne (2 * m) hne spinZ spinZ).smul_left _).smul_right _)).symm
  let L_int : List (Fin (2 * m)) :=
    (List.finRange (m - 1)).flatMap fun j =>
      [(⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)), ⟨2 * j.1 + 2, by omega⟩]
  have hFint_eq : Fint = L_int.foldr (fun j acc => fieldHalfUnitary p j dt * acc) 1 := by
    have hgen : ∀ l : List (Fin (m - 1)),
        l.foldr (fun j acc =>
          (fieldHalfUnitary p ⟨2 * j.1 + 1, by omega⟩ dt *
            fieldHalfUnitary p ⟨2 * j.1 + 2, by omega⟩ dt) * acc) 1 =
        (l.flatMap fun j =>
          [(⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)), ⟨2 * j.1 + 2, by omega⟩]).foldr
          (fun j acc => fieldHalfUnitary p j dt * acc) 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        rw [List.foldr_cons, List.flatMap_cons, List.cons_append, List.singleton_append,
          List.foldr_cons, List.foldr_cons, Matrix.mul_assoc, ih]
    exact hgen (List.finRange (m - 1))
  have hL_nodup : L_int.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp [Fin.ext_iff], ?_⟩
    refine List.Pairwise.imp ?_ (List.nodup_finRange (m - 1))
    intro a b hab x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    apply hab; ext
    rcases hx with rfl | rfl <;> rcases hy with h | h <;>
      (have := congr_arg Fin.val h; dsimp at this; omega)
  have hFint : Fint = NormedSpace.exp (∑ j ∈ L_int.toFinset,
      -(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field j : ℂ)) • siteOp (2 * m) j spinZ) := by
    rw [hFint_eq]; exact hcomm_fin L_int hL_nodup
  have h0_not : (⟨0, by omega⟩ : Fin (2 * m)) ∉ L_int.toFinset := by
    simp only [L_int, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, not_exists]
    intro j hj
    rcases hj with h | h <;> (have := congr_arg Fin.val h; dsimp at this; omega)
  have hlast_not : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ∉ L_int.toFinset := by
    simp only [L_int, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, not_exists]
    intro j hj
    rcases hj with h | h <;> (have := congr_arg Fin.val h; dsimp at this; omega)
  have hpart : (Finset.univ : Finset (Fin (2 * m))) =
      insert ⟨0, by omega⟩ (insert ⟨2 * m - 1, by omega⟩ L_int.toFinset) := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, L_int, List.mem_toFinset, List.mem_flatMap,
      List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false, true_iff]
    by_cases h0 : q.1 = 0
    · left; exact Fin.ext h0
    · by_cases hlast : q.1 = 2 * m - 1
      · right; left; exact Fin.ext hlast
      · right; right
        refine ⟨⟨(q.1 - 1) / 2, by omega⟩, ?_⟩
        by_cases hodd : q.1 % 2 = 1
        · left; ext; dsimp; omega
        · right; ext; dsimp; omega
  rw [trotterFieldHalf_eq, hcomm_fin (List.finRange (2 * m)) (List.nodup_finRange _),
    hFbdy, hFint]
  have hcomm_bi : Commute
      ((-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field ⟨0, by omega⟩ : ℂ)) •
          siteOp (2 * m) ⟨0, by omega⟩ spinZ) +
        (-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field ⟨2 * m - 1, by omega⟩ : ℂ)) •
          siteOp (2 * m) ⟨2 * m - 1, by omega⟩ spinZ))
      (∑ j ∈ L_int.toFinset,
        -(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field j : ℂ)) • siteOp (2 * m) j spinZ) := by
    refine Commute.add_left ?_ ?_ <;>
      refine Commute.sum_right _ _ _ fun b hb => ?_
    · have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ b := fun h => h0_not (h ▸ hb)
      exact ((siteOp_commute_of_ne (2 * m) hne spinZ spinZ).smul_left _).smul_right _
    · have hne : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) ≠ b := fun h => hlast_not (h ▸ hb)
      exact ((siteOp_commute_of_ne (2 * m) hne spinZ spinZ).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm_bi]
  congr 1
  have hfin : (List.finRange (2 * m)).toFinset = Finset.univ := by ext x; simp
  rw [hfin, hpart]
  have hne01 : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * m - 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  rw [Finset.sum_insert (by simp [hne01, h0_not]), Finset.sum_insert hlast_not, add_assoc]

private theorem even_layer_realizable {m : ℕ} (p : XYZParams (2 * m))
    (s : ℝ) (γ : Fin (2 * m) → ℝ) :
    ∃ a : Fin (brickworkEvenLayerSpecs m).length → Fin 4 → ℝ,
      (Circuit.matrix (cnotBlocks (brickworkEvenLayerSpecs m) a) :
        Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) =
        (Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) ^ m •
          ((List.finRange m).foldr
            (fun j acc =>
              ((place (singleWire (⟨2 * j.1, by omega⟩ : Fin (2 * m)))
                  (rotZGate (γ ⟨2 * j.1, by omega⟩)) : Matrix _ _ ℂ) *
                (place (singleWire (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)))
                  (rotZGate (γ ⟨2 * j.1 + 1, by omega⟩)) : Matrix _ _ ℂ) *
                twoSiteUnitary p ⟨2 * j.1, by omega⟩ s) * acc) 1) := by
  let g : Fin m → Circuit (2 * m) := fun j =>
    let q0 : Fin (2 * m) := ⟨2 * j.1, by omega⟩
    let q1 : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
    have h01 : q0 ≠ q1 := by simp [q0, q1, Fin.ext_iff]
    let bi : Fin (2 * m - 1) := ⟨2 * j.1, by omega⟩
    let θ := Real.pi / 2 - (s * p.delta bi) / 2
    let φ := (s * p.alpha bi) / 2 - Real.pi / 2
    let lam := Real.pi / 2 - (s * p.beta bi) / 2
    [placedCnotBlock q1 q0 h01.symm ![φ, -(Real.pi / 2), θ, 0],
     placedCnotBlock q0 q1 h01 ![0, 0, 0, lam],
     placedCnotBlock q1 q0 h01.symm ![0, γ q1, Real.pi / 2 + γ q0, 0]]
  have hex : ∃ a : Fin (brickworkEvenLayerSpecs m).length → Fin 4 → ℝ,
      cnotBlocks (brickworkEvenLayerSpecs m) a = (List.finRange m).flatMap g := by
    rw [brickworkEvenLayerSpecs_eq]
    refine exists_blockAngles_flatMap (List.finRange m)
      (fun j => cnotTripletSpecs (n := 2 * m) (2 * j.1) (by omega)) g fun j _ => ?_
    let bi : Fin (2 * m - 1) := ⟨2 * j.1, by omega⟩
    let θ := Real.pi / 2 - (s * p.delta bi) / 2
    let φ := (s * p.alpha bi) / 2 - Real.pi / 2
    let lam := Real.pi / 2 - (s * p.beta bi) / 2
    exact exists_blockAngles_cnotTriplet (n := 2 * m) (2 * j.1) (by omega)
      ![φ, -(Real.pi / 2), θ, 0] ![0, 0, 0, lam]
      ![0, γ ⟨2 * j.1 + 1, by omega⟩, Real.pi / 2 + γ ⟨2 * j.1, by omega⟩, 0]
  rcases hex with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [ha]
  set ph : ℂ := Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  let U : Fin m → Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ := fun j =>
    (place (singleWire (⟨2 * j.1, by omega⟩ : Fin (2 * m)))
        (rotZGate (γ ⟨2 * j.1, by omega⟩)) : Matrix _ _ ℂ) *
      (place (singleWire (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)))
        (rotZGate (γ ⟨2 * j.1 + 1, by omega⟩)) : Matrix _ _ ℂ) *
      twoSiteUnitary p ⟨2 * j.1, by omega⟩ s
  have hgj : ∀ j : Fin m, (Circuit.matrix (g j) : Matrix _ _ ℂ) = ph • U j := fun j =>
    fig3_three_cnot_placed_identity p ⟨2 * j.1, by omega⟩ (by omega) s
      (γ ⟨2 * j.1, by omega⟩) (γ ⟨2 * j.1 + 1, by omega⟩)
  have hU_comm : ∀ j k : Fin m, j ≠ k → Commute (U j) (U k) := by
    intro j k hjk
    have hjk_val : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    have hdisj : 2 * j.1 + 1 < 2 * k.1 ∨ 2 * k.1 + 1 < 2 * j.1 := by omega
    have hZ : ∀ (q1 q2 : Fin (2 * m)), q1 ≠ q2 → ∀ (t1 t2 : ℝ),
        Commute (place (singleWire q1) (rotZGate t1) :
            Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ)
          (place (singleWire q2) (rotZGate t2) :
            Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) := by
      intro q1 q2 hne t1 t2
      rw [place_rotZGate_eq_siteOp, place_rotZGate_eq_siteOp]
      exact siteOp_commute_of_ne (2 * m) hne _ _
    have hUU : Commute (twoSiteUnitary p ⟨2 * j.1, by omega⟩ s)
        (twoSiteUnitary p ⟨2 * k.1, by omega⟩ s) := by
      rw [twoSiteUnitary_eq, twoSiteUnitary_eq]
      exact (((twoSiteTerm_commute_of_disjoint p hdisj).smul_left _).smul_right _).exp_right
        |>.exp_left
    have hc1 : Commute
        ((place (singleWire (⟨2 * j.1, by omega⟩ : Fin (2 * m)))
            (rotZGate (γ ⟨2 * j.1, by omega⟩)) : Matrix _ _ ℂ) *
          (place (singleWire (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)))
            (rotZGate (γ ⟨2 * j.1 + 1, by omega⟩)) : Matrix _ _ ℂ)) (U k) := by
      refine Commute.mul_left ?_ ?_
      · refine Commute.mul_right (Commute.mul_right ?_ ?_) ?_
        · exact hZ _ _ (by simp [Fin.ext_iff]; omega) _ _
        · exact hZ _ _ (by simp [Fin.ext_iff]; omega) _ _
        · exact twoSiteUnitary_commute_rotZ p ⟨2 * k.1, by omega⟩ ⟨2 * j.1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) s _
      · refine Commute.mul_right (Commute.mul_right ?_ ?_) ?_
        · exact hZ _ _ (by simp [Fin.ext_iff]; omega) _ _
        · exact hZ _ _ (by simp [Fin.ext_iff]; omega) _ _
        · exact twoSiteUnitary_commute_rotZ p ⟨2 * k.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) s _
    have hc2 : Commute (twoSiteUnitary p ⟨2 * j.1, by omega⟩ s) (U k) := by
      refine Commute.mul_right (Commute.mul_right ?_ ?_) hUU
      · exact (twoSiteUnitary_commute_rotZ p ⟨2 * j.1, by omega⟩ ⟨2 * k.1, by omega⟩
          (by dsimp; omega) (by dsimp; omega) s _).symm
      · exact (twoSiteUnitary_commute_rotZ p ⟨2 * j.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega) s _).symm
    exact hc1.mul_left hc2
  have hflat : ∀ (l : List (Fin m)), l.Nodup →
      (Circuit.matrix (l.flatMap g) : Matrix _ _ ℂ) =
        ph ^ l.length • l.foldr (fun j acc => U j * acc) 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul,
        List.length_cons, List.foldr_cons, ih hl.2, hgj x, smul_mul_assoc, mul_smul_comm,
        smul_smul, pow_succ']
      congr 1
      have hcomm_xs : Commute (xs.foldr (fun j acc => U j * acc) 1) (U x) := by
        have hgen : ∀ ms : List (Fin m), (∀ y ∈ ms, y ≠ x) →
            Commute (ms.foldr (fun j acc => U j * acc) 1) (U x) := by
          intro ms hms
          induction ms with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.foldr_cons]
            exact (hU_comm y x (hms y List.mem_cons_self)).mul_left
              (ihy fun z hz => hms z (List.mem_cons_of_mem y hz))
        exact hgen xs fun y hy heq => hl.1 (heq ▸ hy)
      exact hcomm_xs.eq
  have hres := hflat (List.finRange m) (List.nodup_finRange m)
  simpa [List.length_finRange] using hres

private theorem odd_layer_realizable {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    ∃ a : Fin (brickworkOddLayerSpecs m).length → Fin 4 → ℝ,
      (Circuit.matrix (cnotBlocks (brickworkOddLayerSpecs m) a) :
        Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) =
        (Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) ^ (m - 1) •
          ((List.finRange (m - 1)).foldr
            (fun j acc =>
              (fieldHalfUnitary p ⟨2 * j.1 + 1, by omega⟩ dt *
                fieldHalfUnitary p ⟨2 * j.1 + 2, by omega⟩ dt) * acc) 1 *
            trotterOddFull p dt) := by
  let γ : Fin (2 * m) → ℝ := fun q => p.field q * (dt / 2)
  let g : Fin (m - 1) → Circuit (2 * m) := fun j =>
    let q0 : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
    let q1 : Fin (2 * m) := ⟨2 * j.1 + 2, by omega⟩
    have h01 : q0 ≠ q1 := by simp [q0, q1, Fin.ext_iff]
    let bi : Fin (2 * m - 1) := ⟨2 * j.1 + 1, by omega⟩
    let θ := Real.pi / 2 - (dt * p.delta bi) / 2
    let φ := (dt * p.alpha bi) / 2 - Real.pi / 2
    let lam := Real.pi / 2 - (dt * p.beta bi) / 2
    [placedCnotBlock q1 q0 h01.symm ![φ, -(Real.pi / 2), θ, 0],
     placedCnotBlock q0 q1 h01 ![0, 0, 0, lam],
     placedCnotBlock q1 q0 h01.symm ![0, γ q1, Real.pi / 2 + γ q0, 0]]
  have hex : ∃ a : Fin (brickworkOddLayerSpecs m).length → Fin 4 → ℝ,
      cnotBlocks (brickworkOddLayerSpecs m) a = (List.finRange (m - 1)).flatMap g := by
    rw [brickworkOddLayerSpecs_eq]
    refine exists_blockAngles_flatMap (List.finRange (m - 1))
      (fun j => cnotTripletSpecs (n := 2 * m) (2 * j.1 + 1) (by omega)) g fun j _ => ?_
    let bi : Fin (2 * m - 1) := ⟨2 * j.1 + 1, by omega⟩
    let θ := Real.pi / 2 - (dt * p.delta bi) / 2
    let φ := (dt * p.alpha bi) / 2 - Real.pi / 2
    let lam := Real.pi / 2 - (dt * p.beta bi) / 2
    exact exists_blockAngles_cnotTriplet (n := 2 * m) (2 * j.1 + 1) (by omega)
      ![φ, -(Real.pi / 2), θ, 0] ![0, 0, 0, lam]
      ![0, γ ⟨2 * j.1 + 2, by omega⟩, Real.pi / 2 + γ ⟨2 * j.1 + 1, by omega⟩, 0]
  rcases hex with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [ha]
  set ph : ℂ := Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  let Fp : Fin (m - 1) → Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ := fun j =>
    fieldHalfUnitary p ⟨2 * j.1 + 1, by omega⟩ dt * fieldHalfUnitary p ⟨2 * j.1 + 2, by omega⟩ dt
  let Op : Fin (m - 1) → Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ := fun j =>
    twoSiteUnitary p ⟨2 * j.1 + 1, by omega⟩ dt
  have hgj : ∀ j : Fin (m - 1), (Circuit.matrix (g j) : Matrix _ _ ℂ) = ph • (Fp j * Op j) := by
    intro j
    have h := fig3_three_cnot_placed_identity p ⟨2 * j.1 + 1, by omega⟩ (by omega) dt
      (γ ⟨2 * j.1 + 1, by omega⟩) (γ ⟨2 * j.1 + 2, by omega⟩)
    dsimp only [γ] at h
    rw [← fieldHalfUnitary_eq_place_rotZ, ← fieldHalfUnitary_eq_place_rotZ] at h
    exact h
  have hcomm_FO : ∀ j k : Fin (m - 1), j ≠ k → Commute (Fp j) (Op k) := by
    intro j k hjk
    have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    refine Commute.mul_left ?_ ?_
    · exact (twoSiteUnitary_commute_fieldHalf_of_not_mem p ⟨2 * k.1 + 1, by omega⟩
        ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) dt dt).symm
    · exact (twoSiteUnitary_commute_fieldHalf_of_not_mem p ⟨2 * k.1 + 1, by omega⟩
        ⟨2 * j.1 + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega) dt dt).symm
  have hcomm_FF : ∀ j k : Fin (m - 1), j ≠ k → Commute (Fp j) (Fp k) := by
    intro j k hjk
    have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    refine Commute.mul_left (Commute.mul_right ?_ ?_) (Commute.mul_right ?_ ?_)
    · exact fieldHalf_commute p dt (by simp [Fin.ext_iff]; omega)
    · exact fieldHalf_commute p dt (by simp [Fin.ext_iff]; omega)
    · exact fieldHalf_commute p dt (by simp [Fin.ext_iff]; omega)
    · exact fieldHalf_commute p dt (by simp [Fin.ext_iff]; omega)
  have hcomm_OO : ∀ j k : Fin (m - 1), j ≠ k → Commute (Op j) (Op k) := by
    intro j k hjk
    have hdisj : (2 * j.1 + 1) + 1 < 2 * k.1 + 1 ∨ (2 * k.1 + 1) + 1 < 2 * j.1 + 1 := by
      have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h); omega
    dsimp only [Op]
    rw [twoSiteUnitary_eq, twoSiteUnitary_eq]
    exact (((twoSiteTerm_commute_of_disjoint p hdisj).smul_left _).smul_right _).exp_right.exp_left
  have hflat : ∀ (l : List (Fin (m - 1))), l.Nodup →
      (Circuit.matrix (l.flatMap g) : Matrix _ _ ℂ) =
        ph ^ l.length •
          (l.foldr (fun j acc => Fp j * acc) 1 * l.foldr (fun j acc => Op j * acc) 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul,
        List.length_cons, List.foldr_cons, ih hl.2, hgj x, smul_mul_assoc, mul_smul_comm,
        smul_smul, pow_succ']
      congr 1
      set Fxs := xs.foldr (fun j acc => Fp j * acc) 1
      set Oxs := xs.foldr (fun j acc => Op j * acc) 1
      have hc1 : Commute Fxs (Fp x) := by
        have hgen : ∀ ms : List (Fin (m - 1)), (∀ y ∈ ms, y ≠ x) →
            Commute (ms.foldr (fun j acc => Fp j * acc) 1) (Fp x) := by
          intro ms hms
          induction ms with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.foldr_cons]
            exact (hcomm_FF y x (hms y List.mem_cons_self)).mul_left
              (ihy fun z hz => hms z (List.mem_cons_of_mem y hz))
        exact hgen xs fun y hy heq => hl.1 (heq ▸ hy)
      have hc3 : Commute Oxs (Fp x) := by
        have hgen : ∀ ms : List (Fin (m - 1)), (∀ y ∈ ms, y ≠ x) →
            Commute (ms.foldr (fun j acc => Op j * acc) 1) (Fp x) := by
          intro ms hms
          induction ms with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.foldr_cons]
            exact (hcomm_FO x y (hms y List.mem_cons_self).symm).symm.mul_left
              (ihy fun z hz => hms z (List.mem_cons_of_mem y hz))
        exact hgen xs fun y hy heq => hl.1 (heq ▸ hy)
      have hc4 : Commute Oxs (Op x) := by
        have hgen : ∀ ms : List (Fin (m - 1)), (∀ y ∈ ms, y ≠ x) →
            Commute (ms.foldr (fun j acc => Op j * acc) 1) (Op x) := by
          intro ms hms
          induction ms with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.foldr_cons]
            exact (hcomm_OO y x (hms y List.mem_cons_self)).mul_left
              (ihy fun z hz => hms z (List.mem_cons_of_mem y hz))
        exact hgen xs fun y hy heq => hl.1 (heq ▸ hy)
      calc Fxs * Oxs * (Fp x * Op x)
          = Fxs * (Oxs * Fp x) * Op x := by simp only [Matrix.mul_assoc]
        _ = Fxs * (Fp x * Oxs) * Op x := by rw [hc3.eq]
        _ = (Fxs * Fp x) * (Oxs * Op x) := by simp only [Matrix.mul_assoc]
        _ = (Fp x * Fxs) * (Op x * Oxs) := by rw [hc1.eq, hc4.eq]
  have hres := hflat (List.finRange (m - 1)) (List.nodup_finRange (m - 1))
  simpa [List.length_finRange, trotterOddFull_eq, Fp, Op] using hres

private theorem even_layer_factor_fields {m : ℕ} (hm : 1 ≤ m) (p : XYZParams (2 * m))
    (s dt : ℝ) :
    let Fbdy := fieldHalfUnitary p ⟨0, by omega⟩ dt * fieldHalfUnitary p ⟨2 * m - 1, by omega⟩ dt
    let Fint := (List.finRange (m - 1)).foldr
      (fun j acc =>
        (fieldHalfUnitary p ⟨2 * j.1 + 1, by omega⟩ dt *
          fieldHalfUnitary p ⟨2 * j.1 + 2, by omega⟩ dt) * acc) 1
    let γ : Fin (2 * m) → ℝ := fun q =>
      if q.1 = 0 ∨ q.1 = 2 * m - 1 then p.field q * dt else p.field q * (dt / 2)
    (List.finRange m).foldr
      (fun j acc =>
        ((place (singleWire (⟨2 * j.1, by omega⟩ : Fin (2 * m)))
            (rotZGate (γ ⟨2 * j.1, by omega⟩)) : Matrix _ _ ℂ) *
          (place (singleWire (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)))
            (rotZGate (γ ⟨2 * j.1 + 1, by omega⟩)) : Matrix _ _ ℂ) *
          twoSiteUnitary p ⟨2 * j.1, by omega⟩ s) * acc) 1 =
      (Fbdy * Fbdy * Fint) *
        (List.finRange m).foldr (fun j acc => twoSiteUnitary p ⟨2 * j.1, by omega⟩ s * acc) 1 := by
  intro Fbdy Fint γ
  let Zp : Fin m → Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ := fun j =>
    (place (singleWire (⟨2 * j.1, by omega⟩ : Fin (2 * m)))
        (rotZGate (γ ⟨2 * j.1, by omega⟩)) : Matrix _ _ ℂ) *
      (place (singleWire (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m)))
        (rotZGate (γ ⟨2 * j.1 + 1, by omega⟩)) : Matrix _ _ ℂ)
  let Ep : Fin m → Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ := fun j =>
    twoSiteUnitary p ⟨2 * j.1, by omega⟩ s
  have hcomm_ZE : ∀ j k : Fin m, j ≠ k → Commute (Zp j) (Ep k) := by
    intro j k hjk
    have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    refine Commute.mul_left ?_ ?_
    · exact twoSiteUnitary_commute_rotZ p ⟨2 * k.1, by omega⟩ ⟨2 * j.1, by omega⟩
        (by dsimp; omega) (by dsimp; omega) s _
    · exact twoSiteUnitary_commute_rotZ p ⟨2 * k.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega) s _
  have hfactor : ∀ l : List (Fin m), l.Nodup →
      l.foldr (fun j acc => (Zp j * Ep j) * acc) 1 =
        l.foldr (fun j acc => Zp j * acc) 1 * l.foldr (fun j acc => Ep j * acc) 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, ih hl.2]
      have hc : Commute (Ep x) (xs.foldr (fun j acc => Zp j * acc) 1) := by
        have hgen : ∀ ms : List (Fin m), (∀ y ∈ ms, y ≠ x) →
            Commute (Ep x) (ms.foldr (fun j acc => Zp j * acc) 1) := by
          intro ms hms
          induction ms with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.foldr_cons]
            exact (hcomm_ZE y x (hms y List.mem_cons_self)).symm.mul_right
              (ihy fun z hz => hms z (List.mem_cons_of_mem y hz))
        exact hgen xs fun y hy heq => hl.1 (heq ▸ hy)
      calc (Zp x * Ep x) * (xs.foldr (fun j acc => Zp j * acc) 1 *
              xs.foldr (fun j acc => Ep j * acc) 1)
          = Zp x * (Ep x * xs.foldr (fun j acc => Zp j * acc) 1) *
              xs.foldr (fun j acc => Ep j * acc) 1 := by simp only [Matrix.mul_assoc]
        _ = Zp x * (xs.foldr (fun j acc => Zp j * acc) 1 * Ep x) *
              xs.foldr (fun j acc => Ep j * acc) 1 := by rw [hc.eq]
        _ = (Zp x * xs.foldr (fun j acc => Zp j * acc) 1) *
              (Ep x * xs.foldr (fun j acc => Ep j * acc) 1) := by simp only [Matrix.mul_assoc]
  rw [hfactor (List.finRange m) (List.nodup_finRange m)]
  congr 1
  have hZ_exp : ∀ (l : List (Fin (2 * m))), l.Nodup →
      l.foldr (fun q acc =>
        (place (singleWire q) (rotZGate (γ q)) : Matrix _ _ ℂ) * acc) 1 =
      NormedSpace.exp (∑ q ∈ l.toFinset, -(Complex.I * (γ q : ℂ)) • siteOp (2 * m) q spinZ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, List.toFinset_cons]
      rw [ih hl.2, place_rotZGate_eq_siteOp, rotZMatrix_eq_exp, siteOp_exp,
        Finset.sum_insert (by simpa using hl.1)]
      have hsm : siteOp (2 * m) a (-(Complex.I * (γ a : ℂ)) • spinZ) =
          -(Complex.I * (γ a : ℂ)) • siteOp (2 * m) a spinZ := by
        ext y x; simp only [siteOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
      rw [hsm]
      refine (Matrix.exp_add_of_commute _ _ ?_).symm
      refine Commute.sum_right _ _ _ fun b hb => ?_
      have hab : a ≠ b := fun h => hl.1 (h ▸ List.mem_toFinset.mp hb)
      exact ((siteOp_commute_of_ne (2 * m) hab spinZ spinZ).smul_left _).smul_right _
  let L_all : List (Fin (2 * m)) :=
    (List.finRange m).flatMap fun j =>
      [(⟨2 * j.1, by omega⟩ : Fin (2 * m)), ⟨2 * j.1 + 1, by omega⟩]
  have hL_all_eq : (List.finRange m).foldr (fun j acc => Zp j * acc) 1 =
      L_all.foldr (fun q acc =>
        (place (singleWire q) (rotZGate (γ q)) : Matrix _ _ ℂ) * acc) 1 := by
    have hgen : ∀ l : List (Fin m),
        l.foldr (fun j acc => Zp j * acc) 1 =
        (l.flatMap fun j =>
          [(⟨2 * j.1, by omega⟩ : Fin (2 * m)), ⟨2 * j.1 + 1, by omega⟩]).foldr
          (fun q acc =>
            (place (singleWire q) (rotZGate (γ q)) : Matrix _ _ ℂ) * acc) 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        rw [List.foldr_cons, List.flatMap_cons, List.cons_append, List.singleton_append,
          List.foldr_cons, List.foldr_cons, Matrix.mul_assoc, ih]
    exact hgen (List.finRange m)
  have hL_all_nodup : L_all.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp [Fin.ext_iff], ?_⟩
    refine List.Pairwise.imp ?_ (List.nodup_finRange m)
    intro a b hab x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    apply hab; ext
    rcases hx with rfl | rfl <;> rcases hy with h | h <;>
      (have := congr_arg Fin.val h; dsimp at this; omega)
  have hL_all_finset : L_all.toFinset = Finset.univ := by
    ext q
    simp only [L_all, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_univ, iff_true]
    refine ⟨⟨q.1 / 2, by omega⟩, ?_⟩
    by_cases heven : q.1 % 2 = 0
    · left; ext; dsimp; omega
    · right; ext; dsimp; omega
  have hFbdy_mul : Fbdy * Fbdy * Fint = trotterFieldHalf p dt * Fbdy := by
    have hsplit := foldr_fieldHalf_split hm p dt
    dsimp only at hsplit
    rw [hsplit]
    have hcomm_bf : Commute Fbdy Fint := by
      have hgen : ∀ l : List (Fin (m - 1)),
          Commute Fbdy (l.foldr (fun j acc =>
            (fieldHalfUnitary p ⟨2 * j.1 + 1, by omega⟩ dt *
              fieldHalfUnitary p ⟨2 * j.1 + 2, by omega⟩ dt) * acc) 1) := by
        intro l
        induction l with
        | nil => simp
        | cons j tl ih =>
          simp only [List.foldr_cons]
          refine Commute.mul_right ?_ ih
          refine Commute.mul_left (Commute.mul_right ?_ ?_) (Commute.mul_right ?_ ?_)
          · exact fieldHalf_commute p dt (by simp [Fin.ext_iff])
          · exact fieldHalf_commute p dt (by simp [Fin.ext_iff])
          · exact fieldHalf_commute p dt (by simp [Fin.ext_iff]; omega)
          · exact fieldHalf_commute p dt (by simp [Fin.ext_iff]; omega)
      exact hgen (List.finRange (m - 1))
    calc Fbdy * Fbdy * Fint = Fbdy * (Fbdy * Fint) := by simp only [Matrix.mul_assoc]
      _ = Fbdy * (Fint * Fbdy) := by rw [hcomm_bf.eq]
      _ = Fbdy * Fint * Fbdy := by simp only [Matrix.mul_assoc]
  rw [hL_all_eq, hZ_exp L_all hL_all_nodup, hL_all_finset, hFbdy_mul, trotterFieldHalf_eq_exp]
  have hFbdy_exp : Fbdy = NormedSpace.exp
      ((-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field ⟨0, by omega⟩ : ℂ)) •
          siteOp (2 * m) ⟨0, by omega⟩ spinZ) +
        (-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field ⟨2 * m - 1, by omega⟩ : ℂ)) •
          siteOp (2 * m) ⟨2 * m - 1, by omega⟩ spinZ)) := by
    simp only [Fbdy, fieldHalfUnitary_eq]
    have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * m - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    exact (Matrix.exp_add_of_commute _ _
      (((siteOp_commute_of_ne (2 * m) hne spinZ spinZ).smul_left _).smul_right _)).symm
  rw [hFbdy_exp]
  have hcomm_fb : Commute (-(Complex.I * ((dt / 2 : ℝ) : ℂ)) • fieldHamiltonian p)
      ((-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field ⟨0, by omega⟩ : ℂ)) •
          siteOp (2 * m) ⟨0, by omega⟩ spinZ) +
        (-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field ⟨2 * m - 1, by omega⟩ : ℂ)) •
          siteOp (2 * m) ⟨2 * m - 1, by omega⟩ spinZ)) := by
    rw [fieldHamiltonian_eq, Finset.smul_sum]
    refine Commute.sum_left _ _ _ fun q _ => Commute.add_right ?_ ?_
    · by_cases hq : q = ⟨0, by omega⟩
      · subst hq; exact (((Commute.refl _).smul_left _).smul_right _).smul_left _
      · exact (((siteOp_commute_of_ne (2 * m) hq spinZ spinZ).smul_left _).smul_right _).smul_left _
    · by_cases hq : q = ⟨2 * m - 1, by omega⟩
      · subst hq; exact (((Commute.refl _).smul_left _).smul_right _).smul_left _
      · exact (((siteOp_commute_of_ne (2 * m) hq spinZ spinZ).smul_left _).smul_right _).smul_left _
  rw [← Matrix.exp_add_of_commute _ _ hcomm_fb]
  congr 1
  rw [fieldHamiltonian_eq, Finset.smul_sum]
  have hne01 : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * m - 1, by omega⟩ := by
    simp [Fin.ext_iff]; omega
  have hsum_bdy :
      (-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field ⟨0, by omega⟩ : ℂ)) •
          siteOp (2 * m) ⟨0, by omega⟩ spinZ) +
        (-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field ⟨2 * m - 1, by omega⟩ : ℂ)) •
          siteOp (2 * m) ⟨2 * m - 1, by omega⟩ spinZ) =
        ∑ q : Fin (2 * m),
          if q.1 = 0 ∨ q.1 = 2 * m - 1 then
            -(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field q : ℂ)) • siteOp (2 * m) q spinZ
          else 0 := by
    rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin (2 * m)) ⟨2 * m - 1, by omega⟩ hne01]
    · simp
    · intro q _ ⟨h1, h2⟩
      have h1' : q.1 ≠ 0 := fun h => h1 (Fin.ext h)
      have h2' : q.1 ≠ 2 * m - 1 := fun h => h2 (Fin.ext h)
      simp [h1', h2']
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_bdy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [γ]
  split_ifs
  · rw [smul_smul, ← add_smul]; congr 1; push_cast; ring
  · rw [add_zero, smul_smul]; congr 1; push_cast; ring

/-- **Exact Trotter initialization of the brickwork CNOT-block ansatz**
(Fig. 8 `main.tex:170–175`, §3 `main.tex:166–175`):
for every even-length XYZ chain (`m ≥ 1`), every layer count `l ≥ 1`, and every step `dt : ℝ`,
there exist explicit parameters `(initAngles, blockAngles)` for the `l`-layer brickwork circuit
`paramCircuit (2 * m) (brickworkCnotLayout m l) initAngles blockAngles` whose unitary equals
`(suzukiTrotter2 p dt) ^ l` up to a global phase `exp(i Φ)` (specifically
`Φ = -((l + 1) m + l (m - 1)) π / 4`). -/
theorem exists_trotter_init_brickwork {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (p : XYZParams (2 * m)) (dt : ℝ) :
    ∃ (initAngles : Fin (2 * m) → Fin 3 → ℝ)
      (blockAngles : Fin (brickworkCnotLayout m l).length → Fin 4 → ℝ)
      (Φ : ℝ),
      (Circuit.matrix (paramCircuit (2 * m) (brickworkCnotLayout m l) initAngles blockAngles) :
        Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) =
        Complex.exp (Complex.I * (Φ : ℂ)) • (suzukiTrotter2 p dt) ^ l := by
  let Fbdy := fieldHalfUnitary p ⟨0, by omega⟩ dt * fieldHalfUnitary p ⟨2 * m - 1, by omega⟩ dt
  let Fint := (List.finRange (m - 1)).foldr
    (fun j acc =>
      (fieldHalfUnitary p ⟨2 * j.1 + 1, by omega⟩ dt *
        fieldHalfUnitary p ⟨2 * j.1 + 2, by omega⟩ dt) * acc) 1
  have hFbdy_comm_O : Commute Fbdy (trotterOddFull p dt) := by
    rw [trotterOddFull_eq]
    have hgen : ∀ ls : List (Fin (m - 1)),
        Commute Fbdy
          (ls.foldr (fun j acc => twoSiteUnitary p ⟨2 * j.1 + 1, by omega⟩ dt * acc) 1) := by
      intro ls
      induction ls with
      | nil => simp
      | cons j tl ih =>
        simp only [List.foldr_cons]
        refine Commute.mul_right (Commute.mul_left ?_ ?_) ih
        · exact (twoSiteUnitary_commute_fieldHalf_of_not_mem p ⟨2 * j.1 + 1, by omega⟩
            ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega) dt dt).symm
        · exact (twoSiteUnitary_commute_fieldHalf_of_not_mem p ⟨2 * j.1 + 1, by omega⟩
            ⟨2 * m - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) dt dt).symm
    exact hgen (List.finRange (m - 1))
  have hFbdy_comm_Fint : Commute Fbdy Fint := by
    have hgen : ∀ ls : List (Fin (m - 1)),
        Commute Fbdy (ls.foldr (fun j acc =>
          (fieldHalfUnitary p ⟨2 * j.1 + 1, by omega⟩ dt *
            fieldHalfUnitary p ⟨2 * j.1 + 2, by omega⟩ dt) * acc) 1) := by
      intro ls
      induction ls with
      | nil => simp
      | cons j tl ih =>
        simp only [List.foldr_cons]
        refine Commute.mul_right ?_ ih
        refine Commute.mul_left (Commute.mul_right ?_ ?_) (Commute.mul_right ?_ ?_)
        · exact fieldHalf_commute p dt (by simp [Fin.ext_iff])
        · exact fieldHalf_commute p dt (by simp [Fin.ext_iff])
        · exact fieldHalf_commute p dt (by simp [Fin.ext_iff]; omega)
        · exact fieldHalf_commute p dt (by simp [Fin.ext_iff]; omega)
    exact hgen (List.finRange (m - 1))
  have hFOF : trotterFieldHalf p dt * trotterOddFull p dt * trotterFieldHalf p dt =
      (Fint * trotterOddFull p dt) * (Fbdy * Fbdy * Fint) := by
    have hsp := foldr_fieldHalf_split hm p dt
    dsimp only at hsp
    rw [hsp]
    calc Fbdy * Fint * trotterOddFull p dt * (Fbdy * Fint)
        = (Fint * Fbdy) * trotterOddFull p dt * (Fbdy * Fint) := by rw [hFbdy_comm_Fint.eq]
      _ = Fint * (Fbdy * trotterOddFull p dt) * (Fbdy * Fint) := by simp only [Matrix.mul_assoc]
      _ = Fint * (trotterOddFull p dt * Fbdy) * (Fbdy * Fint) := by rw [hFbdy_comm_O.eq]
      _ = (Fint * trotterOddFull p dt) * (Fbdy * Fbdy * Fint) := by simp only [Matrix.mul_assoc]
  set ph : ℂ := Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  have hE_half_f : ∃ a : Fin (brickworkEvenLayerSpecs m).length → Fin 4 → ℝ,
      (Circuit.matrix (cnotBlocks (brickworkEvenLayerSpecs m) a) : Matrix _ _ ℂ) =
        ph ^ m • ((Fbdy * Fbdy * Fint) * trotterEvenHalf p dt) := by
    let γ : Fin (2 * m) → ℝ := fun q =>
      if q.1 = 0 ∨ q.1 = 2 * m - 1 then p.field q * dt else p.field q * (dt / 2)
    obtain ⟨a, ha⟩ := even_layer_realizable p (dt / 2) γ
    refine ⟨a, ?_⟩
    rw [ha, even_layer_factor_fields hm p (dt / 2) dt, trotterEvenHalf_eq]
  have hE_full_f : ∃ a : Fin (brickworkEvenLayerSpecs m).length → Fin 4 → ℝ,
      (Circuit.matrix (cnotBlocks (brickworkEvenLayerSpecs m) a) : Matrix _ _ ℂ) =
        ph ^ m • ((Fbdy * Fbdy * Fint) * trotterEvenFull p dt) := by
    let γ : Fin (2 * m) → ℝ := fun q =>
      if q.1 = 0 ∨ q.1 = 2 * m - 1 then p.field q * dt else p.field q * (dt / 2)
    obtain ⟨a, ha⟩ := even_layer_realizable p dt γ
    refine ⟨a, ?_⟩
    rw [ha, even_layer_factor_fields hm p dt dt, trotterEvenFull_eq]
  have hE_half_0 : ∃ a : Fin (brickworkEvenLayerSpecs m).length → Fin 4 → ℝ,
      (Circuit.matrix (cnotBlocks (brickworkEvenLayerSpecs m) a) : Matrix _ _ ℂ) =
        ph ^ m • trotterEvenHalf p dt := by
    obtain ⟨a, ha⟩ := even_layer_realizable p (dt / 2) (fun _ => 0)
    refine ⟨a, ?_⟩
    rw [ha, trotterEvenHalf_eq]
    simp only [rotZGate_zero, map_one, Submonoid.coe_one, one_mul]
    rfl
  have hO_f : ∃ a : Fin (brickworkOddLayerSpecs m).length → Fin 4 → ℝ,
      (Circuit.matrix (cnotBlocks (brickworkOddLayerSpecs m) a) : Matrix _ _ ℂ) =
        ph ^ (m - 1) • (Fint * trotterOddFull p dt) :=
    odd_layer_realizable p dt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have hprefix : ∀ r : ℕ,
      ∃ a : Fin (brickworkCnotLayout m r).length → Fin 4 → ℝ,
        (Circuit.matrix (cnotBlocks (brickworkCnotLayout m r) a) : Matrix _ _ ℂ) =
          ph ^ ((r + 1) * m + r * (m - 1)) •
            (((Fbdy * Fbdy * Fint) * trotterEvenFull p dt * (Fint * trotterOddFull p dt)) ^ r *
              ((Fbdy * Fbdy * Fint) * trotterEvenHalf p dt)) := by
    intro r
    induction r with
    | zero =>
      rcases hE_half_f with ⟨a, ha⟩
      obtain ⟨a', ha'⟩ := exists_blockAngles_congr (brickworkCnotLayout_zero m).symm ⟨a, rfl⟩
      refine ⟨a', ?_⟩
      simpa [ha'] using ha
    | succ r ih =>
      rcases ih with ⟨a_prev, ha_prev⟩
      rcases hO_f with ⟨a_odd, ha_odd⟩
      rcases hE_full_f with ⟨a_even, ha_even⟩
      have h1 := exists_blockAngles_append (brickworkCnotLayout m r) (brickworkOddLayerSpecs m)
        ⟨a_prev, rfl⟩ ⟨a_odd, rfl⟩
      have h2 := exists_blockAngles_append
        (brickworkCnotLayout m r ++ brickworkOddLayerSpecs m) (brickworkEvenLayerSpecs m)
        h1 ⟨a_even, rfl⟩
      obtain ⟨a_new, ha_new⟩ := exists_blockAngles_congr (brickworkCnotLayout_succ m r).symm h2
      refine ⟨a_new, ?_⟩
      rw [ha_new, Circuit.matrix_append, Circuit.matrix_append,
        Submonoid.coe_mul, Submonoid.coe_mul, ha_even, ha_odd, ha_prev]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
      have hexp : (r + 1) * m + r * (m - 1) + (m - 1) + m =
          (r + 1 + 1) * m + (r + 1) * (m - 1) := by ring
      rw [hexp]
      congr 1
      rw [pow_succ']
      simp only [Matrix.mul_assoc]
  rcases hprefix k with ⟨a_pre, ha_pre⟩
  rcases hO_f with ⟨a_odd, ha_odd⟩
  rcases hE_half_0 with ⟨a_top, ha_top⟩
  have h1 := exists_blockAngles_append (brickworkCnotLayout m k) (brickworkOddLayerSpecs m)
    ⟨a_pre, rfl⟩ ⟨a_odd, rfl⟩
  have h2 := exists_blockAngles_append
    (brickworkCnotLayout m k ++ brickworkOddLayerSpecs m) (brickworkEvenLayerSpecs m)
    h1 ⟨a_top, rfl⟩
  obtain ⟨a_all, ha_all⟩ := exists_blockAngles_congr (brickworkCnotLayout_succ m k).symm h2
  let N : ℕ := (k + 1 + 1) * m + (k + 1) * (m - 1)
  refine ⟨fun _ _ => 0, a_all, -((N : ℝ) * (Real.pi / 4)), ?_⟩
  rw [paramCircuit_eq, Circuit.matrix_append, initEulerLayer_zero_matrix, mul_one]
  change (Circuit.matrix (cnotBlocks (brickworkCnotLayout m (k + 1)) a_all) :
      Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) = _
  rw [ha_all, Circuit.matrix_append, Circuit.matrix_append,
    Submonoid.coe_mul, Submonoid.coe_mul, ha_top, ha_odd, ha_pre]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
  have hN : (k + 1) * m + k * (m - 1) + (m - 1) + m = N := by simp only [N]; ring
  rw [hN]
  have hph : ph ^ N = Complex.exp (Complex.I * ((-((N : ℝ) * (Real.pi / 4)) : ℝ) : ℂ)) := by
    simp only [ph, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hph]
  congr 1
  rw [suzukiTrotter2_pow_succ_fused, hFOF]
  set A := Fint * trotterOddFull p dt
  set B := Fbdy * Fbdy * Fint
  set Ef := trotterEvenFull p dt
  set Eh := trotterEvenHalf p dt
  have hshift : ∀ r : ℕ, A * (B * Ef * A) ^ r = (A * B * Ef) ^ r * A := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', pow_succ', ← Matrix.mul_assoc A, ← Matrix.mul_assoc A,
        ← Matrix.mul_assoc A, Matrix.mul_assoc (A * B * Ef) A, ih]
      simp only [Matrix.mul_assoc]
  calc Eh * (A * (((B * Ef * A) ^ k) * (B * Eh)))
      = Eh * ((A * (B * Ef * A) ^ k) * (B * Eh)) := by simp only [Matrix.mul_assoc]
    _ = Eh * (((A * B * Ef) ^ k * A) * (B * Eh)) := by rw [hshift k]
    _ = Eh * (A * B * Ef) ^ k * (A * B * Eh) := by simp only [Matrix.mul_assoc]

/-! ### Parallel circuit depth: brickwork `O(l)` vs. staircase `Ω(n)` (§1, Fig. 1, Fig. 8) -/

private theorem stepWireTimes_ge {n : ℕ} (t : Fin n → ℕ) (g : PlacedGate n) (w : Fin n) :
    t w ≤ stepWireTimes t g w := by
  rw [stepWireTimes_apply]
  split_ifs with h
  · rcases h with ⟨k, rfl⟩
    exact Nat.le_succ_of_le (Finset.le_sup (f := fun j : Fin g.arity => t (g.wires j))
      (Finset.mem_univ k))
  · exact le_rfl

private theorem foldl_stepWireTimes_ge {n : ℕ} (C : Circuit n) (t : Fin n → ℕ) (w : Fin n) :
    t w ≤ C.foldl stepWireTimes t w := by
  induction C generalizing t with
  | nil => exact le_rfl
  | cons g gs ih =>
    exact le_trans (stepWireTimes_ge t g w) (ih (stepWireTimes t g))

private theorem stepWireTimes_mono {n : ℕ} {t₁ t₂ : Fin n → ℕ} (h : ∀ w, t₁ w ≤ t₂ w)
    (g : PlacedGate n) (w : Fin n) :
    stepWireTimes t₁ g w ≤ stepWireTimes t₂ g w := by
  rw [stepWireTimes_apply, stepWireTimes_apply]
  split_ifs
  · exact Nat.succ_le_succ (Finset.sup_mono_fun fun k _ => h (g.wires k))
  · exact h w

private theorem foldl_stepWireTimes_mono {n : ℕ} (C : Circuit n) {t₁ t₂ : Fin n → ℕ}
    (h : ∀ w, t₁ w ≤ t₂ w) (w : Fin n) :
    C.foldl stepWireTimes t₁ w ≤ C.foldl stepWireTimes t₂ w := by
  induction C generalizing t₁ t₂ with
  | nil => exact h w
  | cons g gs ih =>
    exact ih (stepWireTimes_mono h g)

private theorem stepWireTimes_add_le {n : ℕ} (t : Fin n → ℕ) (d : ℕ) (g : PlacedGate n)
    (w : Fin n) :
    stepWireTimes (fun u => t u + d) g w ≤ stepWireTimes t g w + d := by
  rw [stepWireTimes_apply, stepWireTimes_apply]
  split_ifs
  · have hsup : (Finset.univ.sup fun k : Fin g.arity => t (g.wires k) + d) ≤
        (Finset.univ.sup fun k : Fin g.arity => t (g.wires k)) + d :=
      Finset.sup_le fun k _ =>
        Nat.add_le_add_right
          (Finset.le_sup (f := fun j : Fin g.arity => t (g.wires j)) (Finset.mem_univ k)) d
    omega
  · exact le_rfl

private theorem foldl_stepWireTimes_add_le {n : ℕ} (C : Circuit n) (t : Fin n → ℕ) (d : ℕ)
    (w : Fin n) :
    C.foldl stepWireTimes (fun u => t u + d) w ≤ C.foldl stepWireTimes t w + d := by
  induction C generalizing t with
  | nil => exact le_rfl
  | cons g gs ih =>
    exact le_trans (foldl_stepWireTimes_mono gs (stepWireTimes_add_le t d g) w)
      (ih (stepWireTimes t g))

/-- Parallel depth is sub-additive under circuit concatenation:
`circuitDepth (C ++ D) ≤ circuitDepth C + circuitDepth D`. -/
theorem circuitDepth_append_le {n : ℕ} (C D : Circuit n) :
    circuitDepth (C ++ D) ≤ circuitDepth C + circuitDepth D := by
  rw [circuitDepth_eq, circuitWireTimes_eq, List.foldl_append]
  refine Finset.sup_le fun w _ => ?_
  have hleC : ∀ u : Fin n, C.foldl stepWireTimes (fun _ => 0) u ≤ 0 + circuitDepth C := fun u => by
    rw [zero_add, circuitDepth_eq, circuitWireTimes_eq]
    exact Finset.le_sup (Finset.mem_univ u)
  have hD : D.foldl stepWireTimes (fun _ => 0) w ≤ circuitDepth D := by
    rw [circuitDepth_eq, circuitWireTimes_eq]
    exact Finset.le_sup (Finset.mem_univ w)
  calc D.foldl stepWireTimes (C.foldl stepWireTimes (fun _ => 0)) w
      ≤ D.foldl stepWireTimes (fun _ => 0 + circuitDepth C) w :=
        foldl_stepWireTimes_mono D hleC w
    _ ≤ D.foldl stepWireTimes (fun _ => 0) w + circuitDepth C :=
        foldl_stepWireTimes_add_le D (fun _ => 0) (circuitDepth C) w
    _ ≤ circuitDepth D + circuitDepth C := Nat.add_le_add_right hD _
    _ = circuitDepth C + circuitDepth D := Nat.add_comm _ _

private theorem foldl_stepWireTimes_untouched {n : ℕ} (C : Circuit n) (t : Fin n → ℕ)
    (w : Fin n) (hw : ∀ g ∈ C, ∀ k : Fin g.arity, g.wires k ≠ w) :
    C.foldl stepWireTimes t w = t w := by
  induction C generalizing t with
  | nil => rfl
  | cons g gs ih =>
    have hg : ¬∃ k : Fin g.arity, g.wires k = w := by
      rintro ⟨k, hk⟩; exact hw g List.mem_cons_self k hk
    have hstep : stepWireTimes t g w = t w := by
      rw [stepWireTimes_apply, ite_eq_right hg]
    rw [List.foldl_cons, ih (stepWireTimes t g) (fun g' hg' => hw g' (List.mem_cons_of_mem g hg')),
      hstep]

private theorem foldl_stepWireTimes_le_of_support {n : ℕ} (C : Circuit n) (S : Finset (Fin n))
    (hS : ∀ g ∈ C, ∀ k : Fin g.arity, g.wires k ∈ S) (t : Fin n → ℕ) (B : ℕ)
    (hB : ∀ w ∈ S, t w ≤ B) (w : Fin n) (hw : w ∈ S) :
    C.foldl stepWireTimes t w ≤ B + C.length := by
  induction C generalizing t B with
  | nil => simpa using hB w hw
  | cons g gs ih =>
    have hgS : ∀ k : Fin g.arity, g.wires k ∈ S := hS g List.mem_cons_self
    have ht' : ∀ u ∈ S, stepWireTimes t g u ≤ B + 1 := by
      intro u hu
      rw [stepWireTimes_apply]
      split_ifs
      · exact Nat.succ_le_succ (Finset.sup_le fun k _ => hB (g.wires k) (hgS k))
      · exact Nat.le_succ_of_le (hB u hu)
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (fun g' hg' => hS g' (List.mem_cons_of_mem g hg')) (stepWireTimes t g) (B + 1) ht'

/-- The initial single-qubit Euler rotation layer has parallel depth at most `1`. -/
theorem circuitDepth_initEulerLayer_le (n : ℕ) (initAngles : Fin n → Fin 3 → ℝ) :
    circuitDepth (initEulerLayer n initAngles) ≤ 1 := by
  rw [circuitDepth_eq, circuitWireTimes_eq, initEulerLayer_eq]
  have hgen : ∀ l : List (Fin n), l.Nodup →
      ∀ (t : Fin n → ℕ), (∀ w ∈ l, t w = 0) → (∀ w, t w ≤ 1) →
        ∀ w, (l.map fun j => (⟨1, eulerSingleQubit (initAngles j 0) (initAngles j 1)
          (initAngles j 2), singleWire j⟩ : PlacedGate n)).foldl stepWireTimes t w ≤ 1 := by
    intro l hl
    induction l with
    | nil => intro t _ h1 w; exact h1 w
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      intro t h0 h1 w
      simp only [List.map_cons, List.foldl_cons]
      refine ih hl.2 _ ?_ ?_ w
      · intro u hu
        have hua : u ≠ a := fun heq => hl.1 (heq ▸ hu)
        rw [stepWireTimes_apply]
        have hnot : ¬∃ k : Fin 1, singleWire a k = u := by
          rintro ⟨k, hk⟩; exact hua (by simpa [singleWire_apply] using hk.symm)
        rw [ite_eq_right hnot]
        exact h0 u (List.mem_cons_of_mem a hu)
      · intro u
        rw [stepWireTimes_apply]
        split_ifs
        · have hsup : (Finset.univ.sup fun k : Fin 1 => t (singleWire a k)) = 0 := by
            apply Nat.eq_zero_of_le_zero
            exact Finset.sup_le fun k _ => by
              rw [singleWire_apply]
              exact le_of_eq (h0 a List.mem_cons_self)
          rw [hsup]
        · exact h1 u
  refine Finset.sup_le fun w _ => ?_
  exact hgen (List.finRange n) (List.nodup_finRange n) (fun _ => 0) (fun _ _ => rfl)
    (fun _ => Nat.zero_le 1) w

private theorem circuitDepth_disjoint_triplets_le {n : ℕ} {k : ℕ}
    (specs : Fin k → List (CnotSpec n)) (supp : Fin k → Finset (Fin n))
    (hlen : ∀ j, (specs j).length = 3)
    (hsupp : ∀ j, ∀ s ∈ specs j, s.ctrl ∈ supp j ∧ s.tgt ∈ supp j)
    (hdisj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂))
    (a : Fin ((List.finRange k).flatMap specs).length → Fin 4 → ℝ) :
    circuitDepth (cnotBlocks ((List.finRange k).flatMap specs) a) ≤ 3 := by
  have hpart : ∀ (l : List (Fin k)), l.Nodup →
      ∀ (b : Fin (l.flatMap specs).length → Fin 4 → ℝ) (t : Fin n → ℕ),
      (∀ j ∈ l, ∀ w ∈ supp j, t w = 0) → (∀ w, t w ≤ 3) →
      ∀ w, (cnotBlocks (l.flatMap specs) b).foldl stepWireTimes t w ≤ 3 := by
    intro l hl
    induction l with
    | nil => intro b t _ h3 w; exact h3 w
    | cons j tl ih =>
      rw [List.nodup_cons] at hl
      intro b t h0 h3 w
      have hfl : ((j :: tl).flatMap specs).length =
          (specs j).length + (tl.flatMap specs).length := by
        rw [List.flatMap_cons, List.length_append]
      let b1 : Fin (specs j).length → Fin 4 → ℝ := fun i =>
        b ⟨i.1, by omega⟩
      let b2 : Fin (tl.flatMap specs).length → Fin 4 → ℝ := fun i =>
        b ⟨(specs j).length + i.1, by omega⟩
      have hsplit : cnotBlocks ((j :: tl).flatMap specs) b =
          cnotBlocks (specs j) b1 ++ cnotBlocks (tl.flatMap specs) b2 := by
        rw [cnotBlocks_congr (List.flatMap_cons) b, cnotBlocks_append_split]
      rw [hsplit, List.foldl_append]
      have hsupp_j : ∀ g ∈ cnotBlocks (specs j) b1, ∀ r : Fin g.arity, g.wires r ∈ supp j := by
        intro g hg
        simp only [cnotBlocks, placedOfSpec, List.mem_map, List.mem_finRange, true_and] at hg
        rcases hg with ⟨i, rfl⟩
        have hmem : (specs j).get i ∈ specs j := List.get_mem _ _
        have hs := hsupp j _ hmem
        rw [placedCnotBlock_eq]
        intro r
        fin_cases r
        · simpa [pairWires_zero] using hs.1
        · simpa [pairWires_one] using hs.2
      refine ih hl.2 b2 _ ?_ ?_ w
      · intro j' hj' u hu
        have hne : j ≠ j' := fun heq => hl.1 (heq ▸ hj')
        have hu_not : u ∉ supp j := Finset.disjoint_right.mp (hdisj j j' hne) hu
        rw [foldl_stepWireTimes_untouched _ _ u
          (fun g hg r heq => hu_not (heq ▸ hsupp_j g hg r))]
        exact h0 j' (List.mem_cons_of_mem j hj') u hu
      · intro u
        by_cases hu : u ∈ supp j
        · have hle := foldl_stepWireTimes_le_of_support (cnotBlocks (specs j) b1) (supp j)
            hsupp_j t 0 (fun v hv => le_of_eq (h0 j List.mem_cons_self v hv)) u hu
          have hlen_c : (cnotBlocks (specs j) b1).length = 3 := by
            simp [cnotBlocks, hlen j]
          omega
        · rw [foldl_stepWireTimes_untouched _ _ u
            (fun g hg r heq => hu (heq ▸ hsupp_j g hg r))]
          exact h3 u
  rw [circuitDepth_eq, circuitWireTimes_eq]
  refine Finset.sup_le fun w _ => ?_
  exact hpart (List.finRange k) (List.nodup_finRange k) a (fun _ => 0)
    (fun _ _ _ _ => rfl) (fun _ => Nat.zero_le 3) w

/-- CNOT-block depth of the `l`-layer brickwork ansatz on `2m` qubits is at most
`3 * (2 * l + 1)` — completely independent of qubit count `2m` (§1 `main.tex:51, 60–65`). -/
theorem circuitDepth_brickwork_blocks_le (m l : ℕ)
    (blockAngles : Fin (brickworkCnotLayout m l).length → Fin 4 → ℝ) :
    circuitDepth ((List.finRange (brickworkCnotLayout m l).length).map fun i =>
      let spec := (brickworkCnotLayout m l).get i
      placedCnotBlock spec.ctrl spec.tgt spec.hne (blockAngles i)) ≤ 3 * (2 * l + 1) := by
  have heven : ∀ a : Fin (brickworkEvenLayerSpecs m).length → Fin 4 → ℝ,
      circuitDepth (cnotBlocks (brickworkEvenLayerSpecs m) a) ≤ 3 := fun a => by
    rw [cnotBlocks_congr (brickworkEvenLayerSpecs_eq m) a]
    refine circuitDepth_disjoint_triplets_le
      (fun j : Fin m => cnotTripletSpecs (n := 2 * m) (2 * j.1) (by omega))
      (fun j : Fin m => ({⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩} : Finset (Fin (2 * m))))
      (fun j => length_cnotTripletSpecs _ _) ?_ ?_ _
    · intro j s hs
      simp only [cnotTripletSpecs_eq, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp
    · intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply hne; ext
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        (have := congr_arg Fin.val h; dsimp at this; omega)
  have hodd : ∀ a : Fin (brickworkOddLayerSpecs m).length → Fin 4 → ℝ,
      circuitDepth (cnotBlocks (brickworkOddLayerSpecs m) a) ≤ 3 := fun a => by
    rw [cnotBlocks_congr (brickworkOddLayerSpecs_eq m) a]
    refine circuitDepth_disjoint_triplets_le
      (fun j : Fin (m - 1) => cnotTripletSpecs (n := 2 * m) (2 * j.1 + 1) (by omega))
      (fun j : Fin (m - 1) =>
        ({⟨2 * j.1 + 1, by omega⟩, ⟨2 * j.1 + 2, by omega⟩} : Finset (Fin (2 * m))))
      (fun j => length_cnotTripletSpecs _ _) ?_ ?_ _
    · intro j s hs
      simp only [cnotTripletSpecs_eq, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> simp
    · intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply hne; ext
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        (have := congr_arg Fin.val h; dsimp at this; omega)
  change circuitDepth (cnotBlocks (brickworkCnotLayout m l) blockAngles) ≤ 3 * (2 * l + 1)
  induction l with
  | zero =>
    rw [cnotBlocks_congr (brickworkCnotLayout_zero m) blockAngles]
    exact heven _
  | succ r ih =>
    rw [cnotBlocks_congr (brickworkCnotLayout_succ m r) blockAngles,
      cnotBlocks_append_split, cnotBlocks_append_split]
    calc circuitDepth _
        ≤ circuitDepth _ + circuitDepth _ := circuitDepth_append_le _ _
      _ ≤ (circuitDepth _ + circuitDepth _) + circuitDepth _ :=
          Nat.add_le_add_right (circuitDepth_append_le _ _) _
      _ ≤ (3 * (2 * r + 1) + 3) + 3 :=
          Nat.add_le_add (Nat.add_le_add (ih _) (hodd _)) (heven _)
      _ = 3 * (2 * (r + 1) + 1) := by ring

/-- **Constant-in-`n` parallel depth bound for the full `l`-layer brickwork ansatz**
(§1 `main.tex:51, 60–65`, Fig. 8 `main.tex:170–175`):
for EVERY qubit count `n = 2m`, `paramCircuit (2 * m) (brickworkCnotLayout m l)` has depth at
most `1 + 3 * (2 * l + 1)`. -/
theorem circuitDepth_brickwork_le (m l : ℕ) (initAngles : Fin (2 * m) → Fin 3 → ℝ)
    (blockAngles : Fin (brickworkCnotLayout m l).length → Fin 4 → ℝ) :
    circuitDepth (paramCircuit (2 * m) (brickworkCnotLayout m l) initAngles blockAngles) ≤
      1 + 3 * (2 * l + 1) := by
  rw [paramCircuit_eq]
  exact le_trans (circuitDepth_append_le _ _)
    (Nat.add_le_add (circuitDepth_initEulerLayer_le (2 * m) initAngles)
      (circuitDepth_brickwork_blocks_le m l blockAngles))

private theorem staircase_layer_wire_time_ge {n : ℕ} (hn : 2 ≤ n) (t : Fin n → ℕ)
    (a : Fin (staircaseLayerSpecs n).length → Fin 4 → ℝ) :
    t ⟨0, by omega⟩ + (n - 1) ≤
      (cnotBlocks (staircaseLayerSpecs n) a).foldl stepWireTimes t ⟨n - 1, by omega⟩ := by
  have hlen : (cnotBlocks (staircaseLayerSpecs n) a).length = n - 1 := by
    simp [cnotBlocks, staircaseLayerSpecs_eq]
  have hstep : ∀ (k : ℕ) (hk : k ≤ n - 1),
      t ⟨0, by omega⟩ + k ≤
        ((cnotBlocks (staircaseLayerSpecs n) a).take k).foldl stepWireTimes t
          ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have htake : (cnotBlocks (staircaseLayerSpecs n) a).take (k + 1) =
          (cnotBlocks (staircaseLayerSpecs n) a).take k ++
            [(cnotBlocks (staircaseLayerSpecs n) a)[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set t' := ((cnotBlocks (staircaseLayerSpecs n) a).take k).foldl stepWireTimes t
      have hih : t ⟨0, by omega⟩ + k ≤ t' ⟨k, by omega⟩ := ih (by omega)
      have hg : (cnotBlocks (staircaseLayerSpecs n) a)[k]'(by omega) =
          placedCnotBlock ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp [Fin.ext_iff])
            (a ⟨k, by simp [staircaseLayerSpecs_eq]; omega⟩) := by
        simp [cnotBlocks, placedOfSpec, staircaseLayerSpecs_eq, List.get_eq_getElem]
      rw [hg, stepWireTimes_apply, placedCnotBlock_eq]
      dsimp only
      have hmem : ∃ r : Fin 2,
          pairWires (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ (by simp [Fin.ext_iff]) r =
            ⟨k + 1, by omega⟩ :=
        ⟨1, pairWires_one _ _ _⟩
      rw [ite_eq_left hmem]
      have hle : t' ⟨k, by omega⟩ ≤
          Finset.univ.sup fun r : Fin 2 =>
            t' (pairWires (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ (by simp [Fin.ext_iff]) r) := by
        have h0 := Finset.le_sup (f := fun r : Fin 2 =>
          t' (pairWires (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ (by simp [Fin.ext_iff]) r))
          (Finset.mem_univ (0 : Fin 2))
        simpa [pairWires_zero] using h0
      omega
  have h := hstep (n - 1) le_rfl
  have htake_all : (cnotBlocks (staircaseLayerSpecs n) a).take (n - 1) =
      cnotBlocks (staircaseLayerSpecs n) a := by
    rw [← hlen, List.take_length]
  rwa [htake_all] at h

/-- **Linear-in-`n` parallel depth lower bound for the staircase ansatz**
(§1 `main.tex:51, 60–65`, Fig. 1 `main.tex:57–63`):
for `n ≥ 2` qubits and `L_sc ≥ 1` staircase layers, the CNOT-block depth of `staircaseLayout n L_sc`
is at least `n - 1`. -/
theorem circuitDepth_staircase_blocks_ge {n L_sc : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L_sc)
    (blockAngles : Fin (staircaseLayout n L_sc).length → Fin 4 → ℝ) :
    n - 1 ≤ circuitDepth ((List.finRange (staircaseLayout n L_sc).length).map fun i =>
      let spec := (staircaseLayout n L_sc).get i
      placedCnotBlock spec.ctrl spec.tgt spec.hne (blockAngles i)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L_sc ≠ 0)
  have hlayout : staircaseLayout n (r + 1) = staircaseLayerSpecs n ++ staircaseLayout n r := by
    simp [staircaseLayout_eq, List.replicate_succ]
  change n - 1 ≤ circuitDepth (cnotBlocks (staircaseLayout n (r + 1)) blockAngles)
  rw [cnotBlocks_congr hlayout blockAngles, cnotBlocks_append_split,
    circuitDepth_eq, circuitWireTimes_eq, List.foldl_append]
  calc n - 1 = (0 : ℕ) + (n - 1) := (Nat.zero_add _).symm
    _ ≤ _ := staircase_layer_wire_time_ge hn (fun _ => 0) _
    _ ≤ _ := foldl_stepWireTimes_ge _ _ (⟨n - 1, by omega⟩ : Fin n)
    _ ≤ _ := Finset.le_sup (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))

/-- Full circuit depth lower bound for `paramCircuit n (staircaseLayout n L_sc)`:
at least `n - 1` for `n ≥ 2, L_sc ≥ 1`. -/
theorem circuitDepth_staircase_ge {n L_sc : ℕ} (hn : 2 ≤ n) (hL : 1 ≤ L_sc)
    (initAngles : Fin n → Fin 3 → ℝ)
    (blockAngles : Fin (staircaseLayout n L_sc).length → Fin 4 → ℝ) :
    n - 1 ≤ circuitDepth (paramCircuit n (staircaseLayout n L_sc) initAngles blockAngles) := by
  have hblocks := circuitDepth_staircase_blocks_ge hn hL blockAngles
  rw [paramCircuit_eq, circuitDepth_eq, circuitWireTimes_eq, List.foldl_append]
  rw [circuitDepth_eq, circuitWireTimes_eq] at hblocks
  have hle : ∀ w : Fin n,
      (cnotBlocks (staircaseLayout n L_sc) blockAngles).foldl stepWireTimes (fun _ => 0) w ≤
        (cnotBlocks (staircaseLayout n L_sc) blockAngles).foldl stepWireTimes
          ((initEulerLayer n initAngles).foldl stepWireTimes (fun _ => 0)) w := fun w =>
    foldl_stepWireTimes_mono _ (fun u => Nat.zero_le _) w
  exact le_trans hblocks (Finset.sup_mono_fun fun w _ => hle w)

/-- **Order-of-magnitude depth separation at `n = 100` qubits** (Abstract `main.tex:51`,
§1 `main.tex:60–65`): for `n = 100` (`m = 50`), the 1-layer brickwork CNOT-block depth is at most
`9`, whereas even a single staircase layer has CNOT-block depth at least `99` (`> 10×` deeper). -/
theorem depth_separation_brickwork_vs_staircase
    (bwAngles : Fin (brickworkCnotLayout 50 1).length → Fin 4 → ℝ)
    (scAngles : Fin (staircaseLayout 100 1).length → Fin 4 → ℝ) :
    10 * circuitDepth ((List.finRange (brickworkCnotLayout 50 1).length).map fun i =>
      let spec := (brickworkCnotLayout 50 1).get i
      placedCnotBlock spec.ctrl spec.tgt spec.hne (bwAngles i)) <
    circuitDepth ((List.finRange (staircaseLayout 100 1).length).map fun i =>
      let spec := (staircaseLayout 100 1).get i
      placedCnotBlock spec.ctrl spec.tgt spec.hne (scAngles i)) := by
  have hbw := circuitDepth_brickwork_blocks_le 50 1 bwAngles
  have hsc :=
    circuitDepth_staircase_blocks_ge (n := 100) (L_sc := 1) (by omega) (by omega) scAngles
  omega

/-! ### Algorithm 1 (`AQCtensor`) initialization fidelity and total simulation error (§3) -/

/-- Fidelity is invariant under multiplying either state by a unit-modulus phase `exp(i Φ)`. -/
theorem stateFidelity_phase_left {n : ℕ} (Φ : ℝ) (ψ₁ ψ₂ : Qubits n) :
    stateFidelity (Complex.exp (Complex.I * (Φ : ℂ)) • ψ₁) ψ₂ = stateFidelity ψ₁ ψ₂ := by
  rw [stateFidelity_eq, stateFidelity_eq, inner_smul_left, norm_mul, RCLike.norm_conj]
  have hnorm : ‖Complex.exp (Complex.I * (Φ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I Φ
  rw [hnorm, one_mul]

/-- At the exact Trotter initialization parameters of `exists_trotter_init_brickwork`,
the brickwork circuit reproduces `(U_trott(dt))^l |ψ₀⟩` with unit fidelity (`= 1`) for every
normalized initial state `ψ₀`. -/
theorem trotter_init_fidelity_eq_one {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (p : XYZParams (2 * m)) (dt : ℝ) (ψ₀ : Qubits (2 * m)) (hψ : ‖ψ₀‖ = 1) :
    ∃ (initAngles : Fin (2 * m) → Fin 3 → ℝ)
      (blockAngles : Fin (brickworkCnotLayout m l).length → Fin 4 → ℝ),
      stateFidelity
        (Circuit.eval (paramCircuit (2 * m) (brickworkCnotLayout m l) initAngles blockAngles) ψ₀)
        (Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
          ((suzukiTrotter2 p dt) ^ l) ψ₀) = 1 := by
  obtain ⟨initA, blockA, Φ, hmat⟩ := exists_trotter_init_brickwork hm hl p dt
  refine ⟨initA, blockA, ?_⟩
  have heval : Circuit.eval (paramCircuit (2 * m) (brickworkCnotLayout m l) initA blockA) ψ₀ =
      Complex.exp (Complex.I * (Φ : ℂ)) •
        Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
          ((suzukiTrotter2 p dt) ^ l) ψ₀ := by
    change Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
        (Circuit.matrix (paramCircuit (2 * m) (brickworkCnotLayout m l) initA blockA) :
          Matrix _ _ ℂ) ψ₀ = _
    rw [hmat, map_smul, smul_apply]
  rw [heval, stateFidelity_phase_left, stateFidelity_eq, inner_self_eq_norm_sq_to_K]
  have hunit : (suzukiTrotter2 p dt) ^ l ∈ unitaryGroup (Fin (2 * m) → Bool) ℂ :=
    Submonoid.pow_mem _ (suzukiTrotter2_mem_unitaryGroup p dt) l
  have hnorm : ‖Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
      ((suzukiTrotter2 p dt) ^ l) ψ₀‖ = 1 := by
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hunit ψ₀, hψ]
  rw [hnorm]
  simp

/-- **Algorithm 1 (`AQCtensor`) total state-preparation error bound** (`main.tex:179–188`):
if the compiled unitary `V` prepares `|ψ(t₁)⟩ = e^{-i H_XYZ t₁} |ψ₀⟩` up to error `ε`
(i.e. `‖V |ψ₀⟩ - |ψ(t₁)⟩‖ ≤ ε`), then appending `k ≥ 1` second-order Trotter steps of size
`t₂ / k` (`|t₂| ≤ k`) prepares `|ψ(t₁ + t₂)⟩` via `aqcTensorOutput p (t₂ / k) k V` with total
state error at most `K * |t₂|³ / k² + ε`. -/
theorem aqcTensorOutput_error_bound {m : ℕ} (p : XYZParams (2 * m)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t₁ t₂ ε : ℝ) (k : ℕ), 1 ≤ k → |t₂| ≤ (k : ℝ) →
      ∀ (ψ₀ : Qubits (2 * m)) (_hψ : ‖ψ₀‖ = 1)
        (V : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ),
        ‖Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ) V ψ₀ -
          schrodingerState p t₁ ψ₀‖ ≤ ε →
        ‖Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
            (aqcTensorOutput p (t₂ / (k : ℝ)) k V) ψ₀ -
          schrodingerState p (t₁ + t₂) ψ₀‖ ≤ K * |t₂| ^ 3 / (k : ℝ) ^ 2 + ε := by
  obtain ⟨K, hK, hpow⟩ := suzukiTrotter2_pow_error_bound p
  refine ⟨K, hK, fun t₁ t₂ ε k hk ht₂ ψ₀ hψ V hV => ?_⟩
  let eCLM := Matrix.toEuclideanCLM (n := Fin (2 * m) → Bool) (𝕜 := ℂ)
  let T : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
    (suzukiTrotter2 p (t₂ / (k : ℝ))) ^ k
  have hT_unit : T ∈ unitaryGroup (Fin (2 * m) → Bool) ℂ :=
    Submonoid.pow_mem _ (suzukiTrotter2_mem_unitaryGroup p (t₂ / (k : ℝ))) k
  have hsplit : eCLM (aqcTensorOutput p (t₂ / (k : ℝ)) k V) ψ₀ -
      schrodingerState p (t₁ + t₂) ψ₀ =
      eCLM (T - exactTimeEvolution p t₂) (schrodingerState p t₁ ψ₀) +
        eCLM T (eCLM V ψ₀ - schrodingerState p t₁ ψ₀) := by
    rw [aqcTensorOutput_eq, schrodingerState_eq, schrodingerState_eq,
      add_comm t₁ t₂, exactTimeEvolution_add, map_mul, map_mul, map_sub,
      sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub]
    dsimp only [eCLM, T]
    abel
  rw [hsplit]
  have h1 : ‖eCLM (T - exactTimeEvolution p t₂) (schrodingerState p t₁ ψ₀)‖ ≤
      K * |t₂| ^ 3 / (k : ℝ) ^ 2 := by
    calc ‖eCLM (T - exactTimeEvolution p t₂) (schrodingerState p t₁ ψ₀)‖
        ≤ ‖eCLM (T - exactTimeEvolution p t₂)‖ * ‖schrodingerState p t₁ ψ₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖eCLM (T - exactTimeEvolution p t₂)‖ := by
          rw [norm_schrodingerState, hψ, mul_one]
      _ ≤ K * |t₂| ^ 3 / (k : ℝ) ^ 2 := hpow t₂ k hk ht₂
  have h2 : ‖eCLM T (eCLM V ψ₀ - schrodingerState p t₁ ψ₀)‖ ≤ ε := by
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM T).mp hT_unit]
    exact hV
  exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

end Papers.arxiv_2301_08609
