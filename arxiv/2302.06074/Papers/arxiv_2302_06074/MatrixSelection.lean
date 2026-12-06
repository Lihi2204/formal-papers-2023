module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Wu Lvzhou Li, "Asymptotically optimal
   synthesis of reversible circuits", arXiv:2302.06074v1, https://arxiv.org/abs/2302.06074, DOI:
   https://doi.org/10.1016/j.ic.2024.105235. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06074.LinearSynthesis
public import Papers.arxiv_2302_06074.MultiControlled

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair Selection, Linear Reduction, and `P_e` Construction (Lemmas 7–10)

This module formalizes Lemmas 7, 8, 9, and 10 of arXiv:2302.06074v1 ("Asymptotically optimal
synthesis of reversible circuits" by Xian Wu Lvzhou Li), constructing the `O(n^2 / log n)` encoder
`P_e` that maps `2^{m-1}` selected pairs `(i_t, f i_t)` from `S_P` onto standard basis states
`(e_{2t-1}, e_{2t})` (0-indexed `(e_{2t}, e_{2t+1})`).

## Main definitions

* `Papers.arxiv_2302_06074.mainCoreGateLibrary`: the inverse-closed core
  `{NOT, CNOT, controlled-V_1, controlled-V_1†} ⊆ mainGateLibrary n` (`n ≥ 3`).
* `Papers.arxiv_2302_06074.IsVPrimeMatrix`: the `V'`-only upper-triangular structural invariant of
  Lemma 8 used downstream by Lemma 9.

## Main results

* `Papers.arxiv_2302_06074.select_uv_matrices`: **Lemma 7** (`main.tex:301-358`).
* `Papers.arxiv_2302_06074.construct_R1_upper_triangular`: **Lemma 8** (`main.tex:363-383`).
* `Papers.arxiv_2302_06074.transform_V'_to_identity`: **Lemma 9** (`main.tex:385-404`).
* `Papers.arxiv_2302_06074.construct_Pe_circuit`: **Lemma 10** (`main.tex:408-414`).
-/

namespace Papers.arxiv_2302_06074

open Cslib.Quantum
open scoped BigOperators Matrix

public section

/-! ### Inverse-closed core sublibrary of `mainGateLibrary n` -/

/-- The inverse-closed core sublibrary `{NOT, CNOT, controlled-V_1, controlled-V_1†}`, contained in
`mainGateLibrary n` whenever `n ≥ 3`. -/
@[nolint defsWithUnderscore]
noncomputable def mainCoreGateLibrary : Set (Σ k, Gate k) :=
  {⟨1, Gate.not⟩, ⟨2, Gate.cnot⟩, ⟨2, Gate.controlled (gateV 1)⟩,
   ⟨2, Gate.controlled (gateV 1)⁻¹⟩}

/-- `Gate.not` belongs to `mainCoreGateLibrary`. -/
theorem not_mem_mainCoreGateLibrary : (⟨1, Gate.not⟩ : Σ k, Gate k) ∈ mainCoreGateLibrary := by
  simp [mainCoreGateLibrary]

/-- `Gate.cnot` belongs to `mainCoreGateLibrary`. -/
theorem cnot_mem_mainCoreGateLibrary : (⟨2, Gate.cnot⟩ : Σ k, Gate k) ∈ mainCoreGateLibrary := by
  simp [mainCoreGateLibrary]

/-- For `n ≥ 3`, `mainCoreGateLibrary ⊆ mainGateLibrary n`. -/
theorem mainCoreGateLibrary_subset {n : ℕ} (hn : 3 ≤ n) :
    mainCoreGateLibrary ⊆ mainGateLibrary n := by
  intro g hg
  simp only [mainCoreGateLibrary, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact not_mem_mainGateLibrary n
  · exact cnot_mem_mainGateLibrary n
  · exact controlled_gateV_mem_mainGateLibrary le_rfl (by omega)
  · exact controlled_gateV_inv_mem_mainGateLibrary le_rfl (by omega)

/-- `mainCoreGateLibrary` is closed under circuit inversion (`invCircuit`). -/
theorem invCircuit_isOver_mainCore {n : ℕ} {C : Circuit n} (hC : C.IsOver mainCoreGateLibrary) :
    (invCircuit C).IsOver mainCoreGateLibrary := by
  apply invCircuit_isOver
  intro g hg
  have hmem := hC g hg
  simp only [mainCoreGateLibrary, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h | h
  · rcases g with ⟨a, u, w⟩
    have ha : a = 1 := congrArg Sigma.fst h
    subst ha
    have hu : u = Gate.not := by simpa using h
    subst hu
    left; simp [not_inv]
  · rcases g with ⟨a, u, w⟩
    have ha : a = 2 := congrArg Sigma.fst h
    subst ha
    have hu : u = Gate.cnot := by simpa using h
    subst hu
    right; left; simp [cnot_inv]
  · rcases g with ⟨a, u, w⟩
    have ha : a = 2 := congrArg Sigma.fst h
    subst ha
    have hu : u = Gate.controlled (gateV 1) := by simpa using h
    subst hu
    right; right; right; simp [controlled_inv]
  · rcases g with ⟨a, u, w⟩
    have ha : a = 2 := congrArg Sigma.fst h
    subst ha
    have hu : u = Gate.controlled (gateV 1)⁻¹ := by simpa using h
    subst hu
    right; right; left; simp [controlled_inv]

/-- `toffoliCircuitMain` lies in `mainCoreGateLibrary`. -/
theorem toffoliCircuitMain_isOver_mainCore {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (toffoliCircuitMain c₁ c₂ t h₁₂ h₁t h₂t).IsOver mainCoreGateLibrary :=
  isOver_mono (by
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl <;> simp [mainCoreGateLibrary])
    (toffoli_core_isOver c₁ c₂ t h₁₂ h₁t h₂t)

/-- Linear-cost general `C^m NOT` (`m ≤ n - 2`) over `mainCoreGateLibrary` in `≤ 42 * m + 5` gates.
-/
theorem generalMcnot_cost_linear_mainCore {n m : ℕ} (cs : Fin m ↪ Fin n) (pol : Fin m → Bool)
    (t : Fin n) (ht : t ∉ Set.range cs) (hm : m + 2 ≤ n) :
    ∃ C : Circuit n, C.IsOver mainCoreGateLibrary ∧ C.length ≤ 42 * m + 5 ∧
      ComputesPerm C (generalMcnotPerm cs pol t ht) := by
  have hNot : (⟨1, Gate.not⟩ : Σ a, Gate a) ∈ mainCoreGateLibrary := by
    simp [mainCoreGateLibrary]
  have hCnot : (⟨2, Gate.cnot⟩ : Σ a, Gate a) ∈ mainCoreGateLibrary := by
    simp [mainCoreGateLibrary]
  have hToff : ∀ c₁ c₂ w : Fin n, c₁ ≠ c₂ → ∀ (h₁w : c₁ ≠ w) (h₂w : c₂ ≠ w),
      ∃ C : Circuit n, C.IsOver mainCoreGateLibrary ∧ C.length ≤ 5 ∧
        ComputesPerm C (toffoliPerm c₁ c₂ w h₁w h₂w) :=
    fun c₁ c₂ w h₁₂ h₁w h₂w ↦
      ⟨toffoliCircuitMain c₁ c₂ w h₁₂ h₁w h₂w,
       toffoliCircuitMain_isOver_mainCore c₁ c₂ w h₁₂ h₁w h₂w,
       le_of_eq (toffoli_main_synthesis c₁ c₂ w h₁₂ h₁w h₂w).2.1,
       (toffoli_main_synthesis c₁ c₂ w h₁₂ h₁w h₂w).2.2⟩
  rcases mcnot_cost_linear (K := 5) (by omega) hNot hCnot hToff cs t ht hm with
    ⟨C, hL, hlen, hcomp⟩
  rcases generalMcnot_of_mcnot hNot cs pol t ht hL hcomp with ⟨D, hLD, hlenD, hcompD⟩
  exact ⟨D, hLD, by omega, hcompD⟩

/-! ### Elementary `ZMod 2` linear algebra helpers -/

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma span_finset_card_le {n k : ℕ} (u : Fin k → (Fin n → ZMod 2)) :
    ∃ S : Finset (Fin n → ZMod 2),
      S.card ≤ 2 ^ k ∧ ∀ v, v ∈ Submodule.span (ZMod 2) (Set.range u) ↔ v ∈ S := by
  classical
  let φ : (Fin k → ZMod 2) → (Fin n → ZMod 2) := fun c ↦ ∑ j : Fin k, c j • u j
  refine ⟨Finset.univ.image φ, ?_, fun v ↦ ?_⟩
  · calc (Finset.univ.image φ).card
        ≤ (Finset.univ : Finset (Fin k → ZMod 2)).card := Finset.card_image_le
      _ = 2 ^ k := by simp [ZMod.card]
  · rw [Submodule.mem_span_range_iff_exists_fun, Finset.mem_image]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, Finset.mem_univ c, rfl⟩
    · rintro ⟨c, _, rfl⟩; exact ⟨c, rfl⟩

private lemma exists_not_mem_span_of_lt {n k : ℕ} (hk : k < n) (u : Fin k → (Fin n → ZMod 2)) :
    ∃ w : Fin n → ZMod 2, w ∉ Submodule.span (ZMod 2) (Set.range u) := by
  classical
  rcases span_finset_card_le u with ⟨S, hScard, hSmem⟩
  have hlt : S.card < (Finset.univ : Finset (Fin n → ZMod 2)).card := by
    have huniv : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp [ZMod.card]
    have hpow : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hk
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w, _, hw⟩
  exact ⟨w, fun h ↦ hw ((hSmem w).mp h)⟩

private lemma linearIndependent_snoc_zmod2 {n k : ℕ} {u : Fin k → (Fin n → ZMod 2)}
    (hu : LinearIndependent (ZMod 2) u) {w : Fin n → ZMod 2}
    (hw : w ∉ Submodule.span (ZMod 2) (Set.range u)) :
    LinearIndependent (ZMod 2) (Fin.snoc u w) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hlast : c (Fin.last k) = 0 := by
    rcases zmod2_eq_zero_or_one (c (Fin.last k)) with h0 | h1
    · exact h0
    · exfalso
      rw [h1, one_smul] at hc
      have hneg : w = ∑ j : Fin k, c j.castSucc • u j := by
        ext i
        have hi := congrFun hc i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        have h2 : w i + w i = 0 := by
          rcases zmod2_eq_zero_or_one (w i) with h | h <;> rw [h] <;> decide
        have h3 : (∑ x : Fin k, c x.castSucc • u x) i + w i + w i = 0 + w i :=
          congrArg (· + w i) hi
        rw [add_assoc, h2, add_zero, zero_add] at h3
        exact h3.symm
      apply hw
      rw [hneg, Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun j ↦ c j.castSucc, rfl⟩
  rw [hlast, zero_smul, add_zero] at hc
  have hinit := hu (fun j ↦ c j.castSucc) hc
  intro j
  refine Fin.lastCases hlast (fun i ↦ hinit i) j

private lemma linearIndependent_toGL {n : ℕ} (u : Fin n → (Fin n → ZMod 2))
    (hu : LinearIndependent (ZMod 2) u) :
    ∃ U : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      ∀ j : Fin n, (U : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ Pi.single j (1 : ZMod 2) = u j := by
  let T : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun c ↦ ∑ j : Fin n, c j • u j
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hT_inj : Function.Injective T := by
    intro a b hab
    have hsub : T (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hu (a - b) hsub
    ext j
    exact sub_eq_zero.mp (h0 j)
  have hT_bij : Function.Bijective T := Finite.injective_iff_bijective.mp hT_inj
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := LinearEquiv.ofBijective T hT_bij
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.toLinearMap
  let N : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hc : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext v; simp
    change LinearMap.toMatrix' (e.toLinearMap.comp e.symm.toLinearMap) = 1
    rw [hc, LinearMap.toMatrix'_id]
  have hNM : N * M = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hc : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext v; simp
    change LinearMap.toMatrix' (e.symm.toLinearMap.comp e.toLinearMap) = 1
    rw [hc, LinearMap.toMatrix'_id]
  refine ⟨⟨M, N, hMN, hNM⟩, fun j ↦ ?_⟩
  change M *ᵥ Pi.single j 1 = u j
  rw [LinearMap.toMatrix'_mulVec]
  change ∑ k : Fin n, (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) k • u k = u j
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma extend_linearIndependent_to_gl {n : ℕ} :
    ∀ (d : ℕ) (r : ℕ) (hr : r + d = n) (u : Fin r → (Fin n → ZMod 2)),
      LinearIndependent (ZMod 2) u →
      ∃ U : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
        ∀ j : Fin r, (U : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
          Pi.single ⟨j.val, by omega⟩ (1 : ZMod 2) = u j := by
  intro d
  induction d with
  | zero =>
    intro r hr u hu
    have hrn : r = n := by omega
    subst hrn
    rcases linearIndependent_toGL u hu with ⟨U, hU⟩
    exact ⟨U, fun j ↦ hU j⟩
  | succ d ih =>
    intro r hr u hu
    have hlt : r < n := by omega
    rcases exists_not_mem_span_of_lt hlt u with ⟨w, hw⟩
    have hsnoc := linearIndependent_snoc_zmod2 hu hw
    rcases ih (r + 1) (by omega) (Fin.snoc u w) hsnoc with ⟨U, hU⟩
    refine ⟨U, fun j ↦ ?_⟩
    have hj := hU j.castSucc
    simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using hj

private lemma unitUpperTri_toGL {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hupper : ∀ i j : Fin n, j < i → M i j = 0) (hdiag : ∀ i : Fin n, M i i = 1) :
    ∃ U : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      (U : Matrix (Fin n) (Fin n) (ZMod 2)) = M := by
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    intro a b hab
    have hsub : M *ᵥ (a - b) = 0 := by
      change Matrix.mulVecLin M (a - b) = 0
      rw [map_sub, hab, sub_self]
    have hzero : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val < d → (a - b) i = 0 := by
      intro d
      induction d with
      | zero => intro i hi; omega
      | succ d ih =>
        intro i hi
        have hrow := congrFun hsub i
        change ∑ j : Fin n, M i j * (a - b) j = 0 at hrow
        have hsum : ∑ j : Fin n, M i j * (a - b) j = (a - b) i := by
          rw [Finset.sum_eq_single i]
          · rw [hdiag i, one_mul]
          · intro j _ hji
            by_cases hlt : j < i
            · rw [hupper i j hlt, zero_mul]
            · have hgt : i.val < j.val := by
                have := Nat.le_of_not_lt hlt
                have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
                omega
              rw [ih j (by omega), mul_zero]
          · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
        rw [hsum] at hrow
        exact hrow
    ext i
    exact sub_eq_zero.mp (hzero n i (by omega))
  have hbij : Function.Bijective (Matrix.mulVecLin M) := Finite.injective_iff_bijective.mp hinj
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearEquiv.ofBijective (Matrix.mulVecLin M) hbij
  let N : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
  have hMe : LinearMap.toMatrix' e.toLinearMap = M := by
    ext i j
    change (M *ᵥ Pi.single j (1 : ZMod 2)) i = M i j
    rw [Matrix.mulVec_single_one]
    rfl
  have hMN : M * N = 1 := by
    rw [← hMe, ← LinearMap.toMatrix'_mul]
    have hc : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext v; simp
    change LinearMap.toMatrix' (e.toLinearMap.comp e.symm.toLinearMap) = 1
    rw [hc, LinearMap.toMatrix'_id]
  have hNM : N * M = 1 := by
    rw [← hMe, ← LinearMap.toMatrix'_mul]
    have hc : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext v; simp
    change LinearMap.toMatrix' (e.symm.toLinearMap.comp e.toLinearMap) = 1
    rw [hc, LinearMap.toMatrix'_id]
  exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

/-! ### Lemma 7 (`main.tex:301-358`) -/

private lemma select_uv_step {n : ℕ} (f : Equiv.Perm (Fin n → Bool))
    (k : ℕ) (hk_lt : 2 * k + 1 ≤ n / 2 - 1) (hcard : 2 ^ (n / 2 - 1) < (changedSet f).card)
    (u : Fin (2 * k) → (Fin n → ZMod 2)) (hu : LinearIndependent (ZMod 2) u) :
    ∃ (a : Fin n → Bool) (z : Fin n → ZMod 2),
      a ∈ changedSet f ∧
      bitVecEquiv n a ∉ Submodule.span (ZMod 2) (Set.range u) ∧
      bitVecEquiv n (f a) ∉ Submodule.span (ZMod 2) (Set.range u) ∧
      LinearIndependent (ZMod 2) (Fin.snoc (Fin.snoc u (bitVecEquiv n a)) z) ∧
      (k = 0 → z = bitVecEquiv n (f a)) ∧
      (bitVecEquiv n (f a) = z ∨
        ∃ coeff : Fin (2 * k) → ZMod 2, (∃ r, coeff r = 1) ∧
          bitVecEquiv n (f a) = bitVecEquiv n a + ∑ r : Fin (2 * k), coeff r • u r) := by
  classical
  rcases span_finset_card_le u with ⟨S, hScard, hSmem⟩
  let S_bits : Finset (Fin n → Bool) := S.image (bitVecEquiv n).symm
  let bad : Finset (Fin n → Bool) := S_bits ∪ S_bits.image f.symm
  have hSbits : S_bits.card ≤ 2 ^ (2 * k) := le_trans Finset.card_image_le hScard
  have hbad : bad.card ≤ 2 ^ (2 * k + 1) := by
    calc bad.card
        ≤ S_bits.card + (S_bits.image f.symm).card := Finset.card_union_le _ _
      _ ≤ S_bits.card + S_bits.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 2 ^ (2 * k) + 2 ^ (2 * k) := by omega
      _ = 2 ^ (2 * k + 1) := by rw [pow_succ, mul_two]
  have hlt : bad.card < (changedSet f).card := by
    have hpow : 2 ^ (2 * k + 1) ≤ 2 ^ (n / 2 - 1) := Nat.pow_le_pow_right (by norm_num) hk_lt
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨a, ha_mem, ha_notbad⟩
  have ha_not : bitVecEquiv n a ∉ Submodule.span (ZMod 2) (Set.range u) := by
    intro hmem
    apply ha_notbad
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨bitVecEquiv n a, (hSmem _).mp hmem, ?_⟩)
    simp
  have hfa_not : bitVecEquiv n (f a) ∉ Submodule.span (ZMod 2) (Set.range u) := by
    intro hmem
    apply ha_notbad
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f a, ?_, by simp⟩)
    exact Finset.mem_image.mpr ⟨bitVecEquiv n (f a), (hSmem _).mp hmem, by simp⟩
  let u1 : Fin (2 * k + 1) → (Fin n → ZMod 2) := Fin.snoc u (bitVecEquiv n a)
  have hu1 : LinearIndependent (ZMod 2) u1 := linearIndependent_snoc_zmod2 hu ha_not
  by_cases hfa_in : bitVecEquiv n (f a) ∈ Submodule.span (ZMod 2) (Set.range u1)
  · have hk_ne : k ≠ 0 := by
      rintro rfl
      rw [Submodule.mem_span_range_iff_exists_fun] at hfa_in
      rcases hfa_in with ⟨c, hc⟩
      have hsum : ∑ j : Fin (2 * 0 + 1), c j • u1 j = c 0 • bitVecEquiv n a := by
        rw [Fin.sum_univ_one]
        change c 0 • Fin.snoc (α := fun _ ↦ Fin n → ZMod 2) u (bitVecEquiv n a) (Fin.last (2 * 0)) =
          c 0 • bitVecEquiv n a
        rw [Fin.snoc_last]
      rw [hsum] at hc
      rcases zmod2_eq_zero_or_one (c 0) with h0 | h1
      · rw [h0, zero_smul] at hc
        apply hfa_not
        rw [← hc]
        exact Submodule.zero_mem _
      · rw [h1, one_smul] at hc
        have hfae : f a = a := (bitVecEquiv n).injective hc.symm
        exact (mem_changedSet_iff f a).mp ha_mem hfae
    have hlt_n : 2 * k + 1 < n := by omega
    rcases exists_not_mem_span_of_lt hlt_n u1 with ⟨l, hl⟩
    have hu2 : LinearIndependent (ZMod 2) (Fin.snoc u1 l) := linearIndependent_snoc_zmod2 hu1 hl
    rw [Submodule.mem_span_range_iff_exists_fun] at hfa_in
    rcases hfa_in with ⟨c, hc⟩
    rw [Fin.sum_univ_castSucc] at hc
    simp only [u1, Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hclast : c (Fin.last (2 * k)) = 1 := by
      rcases zmod2_eq_zero_or_one (c (Fin.last (2 * k))) with h0 | h1
      · exfalso
        rw [h0, zero_smul, add_zero] at hc
        apply hfa_not
        rw [← hc, Submodule.mem_span_range_iff_exists_fun]
        exact ⟨fun r ↦ c r.castSucc, rfl⟩
      · exact h1
    rw [hclast, one_smul] at hc
    have hnonzero : ∃ r : Fin (2 * k), c r.castSucc = 1 := by
      by_contra hall
      push Not at hall
      have h0 : ∀ r : Fin (2 * k), c r.castSucc = 0 := fun r ↦ by
        rcases zmod2_eq_zero_or_one (c r.castSucc) with h | h
        · exact h
        · exact False.elim (hall r h)
      have hsum0 : ∑ r : Fin (2 * k), c r.castSucc • u r = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        rw [h0 r, zero_smul]
      rw [hsum0, zero_add] at hc
      exact (mem_changedSet_iff f a).mp ha_mem ((bitVecEquiv n).injective hc.symm)
    refine ⟨a, l, ha_mem, ha_not, hfa_not, hu2, fun hk0 ↦ False.elim (hk_ne hk0),
      Or.inr ⟨fun r ↦ c r.castSucc, hnonzero, ?_⟩⟩
    rw [← hc, add_comm]
  · have hu2 : LinearIndependent (ZMod 2) (Fin.snoc u1 (bitVecEquiv n (f a))) :=
      linearIndependent_snoc_zmod2 hu1 hfa_in
    exact ⟨a, bitVecEquiv n (f a), ha_mem, ha_not, hfa_not, hu2, fun _ ↦ rfl, Or.inl rfl⟩

/-- **Lemma 7 (`main.tex:301-358`)**: for `n ≥ 4`, `m = Nat.log 2 n - 1`,
and any permutation `f` with `|S_P| > 2^{n/2 - 1}`, we can select `2^{m-1}` pairs `(i_t, f i_t)`
from `S_P` and `2^m` vectors `U, V : Fin (2^m) → (Fin n → ZMod 2)` satisfying linear independence
of `U`, `z_1 = x_{i_1}` (`U 1 = V 1`), non-membership of `V (2t)` and `V (2t+1)` in
`span {U 0, ..., U (2t-1)}`, pairwise distinctness of `V`, and Properties (1) and (2)
(`main.tex:346-358`). -/
theorem select_uv_matrices {n : ℕ} (hn : 4 ≤ n) (f : Equiv.Perm (Fin n → Bool))
    (hcard : 2 ^ (n / 2 - 1) < (changedSet f).card) :
    let m := Nat.log 2 n - 1
    ∃ (pairs : Fin (2 ^ (m - 1)) → (Fin n → Bool))
      (U V : Fin (2 ^ m) → (Fin n → ZMod 2)),
      (∀ t, pairs t ∈ changedSet f) ∧
      (∀ t : Fin (2 ^ (m - 1)),
        V ⟨2 * t.val, by
          have hm1 : 1 ≤ m := by
            have : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
            omega
          have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
            have : m = (m - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ']
          omega⟩ = bitVecEquiv n (pairs t)) ∧
      (∀ t : Fin (2 ^ (m - 1)),
        V ⟨2 * t.val + 1, by
          have hm1 : 1 ≤ m := by
            have : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
            omega
          have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
            have : m = (m - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ']
          omega⟩ = bitVecEquiv n (f (pairs t))) ∧
      LinearIndependent (ZMod 2) U ∧
      Function.Injective V ∧
      (∀ j : Fin (2 ^ m), j.val % 2 = 0 ∨ j.val = 1 → V j = U j) ∧
      (∀ j : Fin (2 ^ m), j.val % 2 = 1 → 3 ≤ j.val →
        V j = U j ∨ ∃ coeff : Fin (j.val - 1) → ZMod 2, (∃ r, coeff r = 1) ∧
          V j = U ⟨j.val - 1, by omega⟩ +
            ∑ r : Fin (j.val - 1), coeff r • U ⟨r.val, by omega⟩) := by
  intro m
  have hlog2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have h2m_half : 2 ^ m ≤ n / 2 := by
    have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hsplit : 2 ^ Nat.log 2 n = 2 * 2 ^ m := by
      have : Nat.log 2 n = m + 1 := by dsimp only [m]; omega
      rw [this, pow_succ']
    omega
  have h2m_eq : 2 * 2 ^ (m - 1) = 2 ^ m := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have hrec : ∀ k : ℕ, k ≤ 2 ^ (m - 1) →
      ∃ (pairs : Fin k → (Fin n → Bool))
        (U V : Fin (2 * k) → (Fin n → ZMod 2)),
        (∀ t, pairs t ∈ changedSet f) ∧
        (∀ t : Fin k, V ⟨2 * t.val, by omega⟩ = bitVecEquiv n (pairs t)) ∧
        (∀ t : Fin k, V ⟨2 * t.val + 1, by omega⟩ = bitVecEquiv n (f (pairs t))) ∧
        LinearIndependent (ZMod 2) U ∧
        (∀ j : Fin (2 * k), V j ∈ Submodule.span (ZMod 2) (Set.range U)) ∧
        Function.Injective V ∧
        (∀ j : Fin (2 * k), j.val % 2 = 0 ∨ j.val = 1 → V j = U j) ∧
        (∀ j : Fin (2 * k), j.val % 2 = 1 → 3 ≤ j.val →
          V j = U j ∨ ∃ coeff : Fin (j.val - 1) → ZMod 2, (∃ r, coeff r = 1) ∧
            V j = U ⟨j.val - 1, by omega⟩ +
              ∑ r : Fin (j.val - 1), coeff r • U ⟨r.val, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, Fin.elim0,
        fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
        by rw [Fintype.linearIndependent_iff]; intro c _ i; exact Fin.elim0 i,
        fun j ↦ Fin.elim0 j,
        fun a _ _ ↦ Fin.elim0 a, fun j _ ↦ Fin.elim0 j, fun j _ _ ↦ Fin.elim0 j⟩
    | succ k ih =>
      intro hk_le
      rcases ih (by omega) with ⟨pairs, U, V, hmem, hVe, hVo, hUli, hVspan, hVinj, hP1, hP2⟩
      have hk_lt : 2 * k + 1 ≤ n / 2 - 1 := by omega
      rcases select_uv_step f k hk_lt hcard U hUli with
        ⟨a, z, ha_mem, ha_not, hfa_not, hU'li, hzk0, hprop⟩
      let pairs' : Fin (k + 1) → (Fin n → Bool) := Fin.snoc pairs a
      let U1 : Fin (2 * k + 1) → (Fin n → ZMod 2) := Fin.snoc U (bitVecEquiv n a)
      let U' : Fin (2 * (k + 1)) → (Fin n → ZMod 2) :=
        fun j ↦ (Fin.snoc (α := fun _ ↦ Fin n → ZMod 2) U1 z) ⟨j.val, by have := j.isLt; omega⟩
      let V1 : Fin (2 * k + 1) → (Fin n → ZMod 2) := Fin.snoc V (bitVecEquiv n a)
      let V' : Fin (2 * (k + 1)) → (Fin n → ZMod 2) :=
        fun j ↦ (Fin.snoc (α := fun _ ↦ Fin n → ZMod 2) V1 (bitVecEquiv n (f a)))
          ⟨j.val, by have := j.isLt; omega⟩
      have hU'_lt : ∀ (j : Fin (2 * (k + 1))) (hj : j.val < 2 * k), U' j = U ⟨j.val, hj⟩ := by
        intro j hj
        have h1 : (⟨j.val, by omega⟩ : Fin (2 * k + 2)) =
            (⟨j.val, by omega⟩ : Fin (2 * k + 1)).castSucc := Fin.ext rfl
        have h2 : (⟨j.val, by omega⟩ : Fin (2 * k + 1)) =
            (⟨j.val, hj⟩ : Fin (2 * k)).castSucc := Fin.ext rfl
        dsimp only [U']
        rw [h1, Fin.snoc_castSucc, h2]
        dsimp only [U1]
        rw [Fin.snoc_castSucc]
      have hU'_2k : U' ⟨2 * k, by omega⟩ = bitVecEquiv n a := by
        have h1 : (⟨2 * k, by omega⟩ : Fin (2 * k + 2)) = (Fin.last (2 * k)).castSucc := Fin.ext rfl
        dsimp only [U']
        rw [h1, Fin.snoc_castSucc]
        dsimp only [U1]
        rw [Fin.snoc_last]
      have hU'_2k1 : U' ⟨2 * k + 1, by omega⟩ = z := by
        have h1 : (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2)) = Fin.last (2 * k + 1) := Fin.ext rfl
        dsimp only [U']
        rw [h1, Fin.snoc_last]
      have hV'_lt : ∀ (j : Fin (2 * (k + 1))) (hj : j.val < 2 * k), V' j = V ⟨j.val, hj⟩ := by
        intro j hj
        have h1 : (⟨j.val, by omega⟩ : Fin (2 * k + 2)) =
            (⟨j.val, by omega⟩ : Fin (2 * k + 1)).castSucc := Fin.ext rfl
        have h2 : (⟨j.val, by omega⟩ : Fin (2 * k + 1)) =
            (⟨j.val, hj⟩ : Fin (2 * k)).castSucc := Fin.ext rfl
        dsimp only [V']
        rw [h1, Fin.snoc_castSucc, h2]
        dsimp only [V1]
        rw [Fin.snoc_castSucc]
      have hV'_2k : V' ⟨2 * k, by omega⟩ = bitVecEquiv n a := by
        have h1 : (⟨2 * k, by omega⟩ : Fin (2 * k + 2)) = (Fin.last (2 * k)).castSucc := Fin.ext rfl
        dsimp only [V']
        rw [h1, Fin.snoc_castSucc]
        dsimp only [V1]
        rw [Fin.snoc_last]
      have hV'_2k1 : V' ⟨2 * k + 1, by omega⟩ = bitVecEquiv n (f a) := by
        have h1 : (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2)) = Fin.last (2 * k + 1) := Fin.ext rfl
        dsimp only [V']
        rw [h1, Fin.snoc_last]
      have hU_sub : Submodule.span (ZMod 2) (Set.range U) ≤
          Submodule.span (ZMod 2) (Set.range U') := by
        apply Submodule.span_mono
        rintro _ ⟨r, rfl⟩
        exact ⟨⟨r.val, by omega⟩, hU'_lt ⟨r.val, by omega⟩ r.isLt⟩
      refine ⟨pairs', U', V', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simpa [pairs'] using ha_mem
        · simpa [pairs'] using hmem i
      · intro t
        by_cases ht : t.val < k
        · have hts : t = (⟨t.val, ht⟩ : Fin k).castSucc := Fin.ext rfl
          rw [hV'_lt _ (show 2 * t.val < 2 * k by omega), hVe ⟨t.val, ht⟩]
          dsimp only [pairs']; conv_rhs => rw [hts, Fin.snoc_castSucc]
        · have htk : t.val = k := by omega
          have htl : t = Fin.last k := Fin.ext htk
          have hidx : (⟨2 * t.val, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * k, by omega⟩ :=
            Fin.ext (show 2 * t.val = 2 * k by omega)
          rw [hidx, hV'_2k]
          dsimp only [pairs']; rw [htl, Fin.snoc_last]
      · intro t
        by_cases ht : t.val < k
        · have hts : t = (⟨t.val, ht⟩ : Fin k).castSucc := Fin.ext rfl
          rw [hV'_lt _ (show 2 * t.val + 1 < 2 * k by omega), hVo ⟨t.val, ht⟩]
          dsimp only [pairs']; conv_rhs => rw [hts, Fin.snoc_castSucc]
        · have htk : t.val = k := by omega
          have htl : t = Fin.last k := Fin.ext htk
          have hidx : (⟨2 * t.val + 1, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * k + 1, by omega⟩ :=
            Fin.ext (show 2 * t.val + 1 = 2 * k + 1 by omega)
          rw [hidx, hV'_2k1]
          dsimp only [pairs']; rw [htl, Fin.snoc_last]
      · let eqv : Fin (2 * (k + 1)) ≃ Fin (2 * k + 1 + 1) :=
          { toFun := fun j ↦ ⟨j.val, by omega⟩
            invFun := fun j ↦ ⟨j.val, by omega⟩
            left_inv := fun j ↦ Fin.ext rfl
            right_inv := fun j ↦ Fin.ext rfl }
        exact hU'li.comp eqv eqv.injective
      · intro j
        by_cases hj : j.val < 2 * k
        · rw [hV'_lt j hj]
          exact hU_sub (hVspan ⟨j.val, hj⟩)
        · by_cases hj2k : j.val = 2 * k
          · have : j = ⟨2 * k, by omega⟩ := Fin.ext hj2k
            rw [this, hV'_2k, ← hU'_2k]
            exact Submodule.subset_span ⟨⟨2 * k, by omega⟩, rfl⟩
          · have : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (show j.val = 2 * k + 1 by omega)
            rw [this, hV'_2k1]
            rcases hprop with hfz | ⟨coeff, _, hcomb⟩
            · rw [hfz, ← hU'_2k1]
              exact Submodule.subset_span ⟨⟨2 * k + 1, by omega⟩, rfl⟩
            · rw [hcomb]
              apply Submodule.add_mem
              · rw [← hU'_2k]; exact Submodule.subset_span ⟨⟨2 * k, by omega⟩, rfl⟩
              · apply hU_sub
                rw [Submodule.mem_span_range_iff_exists_fun]
                exact ⟨coeff, rfl⟩
      · intro i j hij
        by_cases hi : i.val < 2 * k <;> by_cases hj : j.val < 2 * k
        · rw [hV'_lt i hi, hV'_lt j hj] at hij
          have heq := congrArg Fin.val (hVinj hij)
          exact Fin.ext heq
        · exfalso
          rw [hV'_lt i hi] at hij
          have hin : V' j ∈ Submodule.span (ZMod 2) (Set.range U) := hij ▸ hVspan ⟨i.val, hi⟩
          by_cases hj2k : j.val = 2 * k
          · have : j = ⟨2 * k, by omega⟩ := Fin.ext hj2k
            rw [this, hV'_2k] at hin; exact ha_not hin
          · have : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (show j.val = 2 * k + 1 by omega)
            rw [this, hV'_2k1] at hin; exact hfa_not hin
        · exfalso
          rw [hV'_lt j hj] at hij
          have hin : V' i ∈ Submodule.span (ZMod 2) (Set.range U) := hij.symm ▸ hVspan ⟨j.val, hj⟩
          by_cases hi2k : i.val = 2 * k
          · have : i = ⟨2 * k, by omega⟩ := Fin.ext hi2k
            rw [this, hV'_2k] at hin; exact ha_not hin
          · have : i = ⟨2 * k + 1, by omega⟩ := Fin.ext (show i.val = 2 * k + 1 by omega)
            rw [this, hV'_2k1] at hin; exact hfa_not hin
        · by_cases hi2k : i.val = 2 * k <;> by_cases hj2k : j.val = 2 * k
          · exact Fin.ext (by omega)
          · exfalso
            have hi' : i = ⟨2 * k, by omega⟩ := Fin.ext hi2k
            have hj' : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (show j.val = 2 * k + 1 by omega)
            rw [hi', hj', hV'_2k, hV'_2k1] at hij
            exact (mem_changedSet_iff f a).mp ha_mem ((bitVecEquiv n).injective hij.symm)
          · exfalso
            have hi' : i = ⟨2 * k + 1, by omega⟩ := Fin.ext (show i.val = 2 * k + 1 by omega)
            have hj' : j = ⟨2 * k, by omega⟩ := Fin.ext hj2k
            rw [hi', hj', hV'_2k, hV'_2k1] at hij
            exact (mem_changedSet_iff f a).mp ha_mem ((bitVecEquiv n).injective hij)
          · exact Fin.ext (by omega)
      · intro j hjcond
        by_cases hj : j.val < 2 * k
        · rw [hV'_lt j hj, hU'_lt j hj]
          exact hP1 ⟨j.val, hj⟩ hjcond
        · by_cases hj2k : j.val = 2 * k
          · have : j = ⟨2 * k, by omega⟩ := Fin.ext hj2k
            rw [this, hV'_2k, hU'_2k]
          · have hj1 : j.val = 1 := by omega
            have hk0 : k = 0 := by omega
            have : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (show j.val = 2 * k + 1 by omega)
            rw [this, hV'_2k1, hU'_2k1, hzk0 hk0]
      · intro j hjodd hj3
        by_cases hj : j.val < 2 * k
        · rw [hV'_lt j hj, hU'_lt j hj]
          rcases hP2 ⟨j.val, hj⟩ hjodd hj3 with heq | ⟨coeff, hnz, hcomb⟩
          · exact Or.inl heq
          · refine Or.inr ⟨coeff, hnz, ?_⟩
            rw [hcomb, hU'_lt ⟨j.val - 1, by omega⟩ (show j.val - 1 < 2 * k by omega)]
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hU'_lt ⟨r.val, by omega⟩ (show r.val < 2 * k by omega)]
        · have hj_eq : j = ⟨2 * k + 1, by omega⟩ := Fin.ext (show j.val = 2 * k + 1 by omega)
          rw [hj_eq, hV'_2k1, hU'_2k1]
          rcases hprop with hfz | ⟨coeff, hnz, hcomb⟩
          · exact Or.inl hfz
          · have hsub : (⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1))).val - 1 = 2 * k := rfl
            refine Or.inr ⟨fun r ↦ coeff ⟨r.val, by omega⟩, ?_, ?_⟩
            · rcases hnz with ⟨r, hr⟩
              exact ⟨⟨r.val, by omega⟩, hr⟩
            · rw [hcomb]
              have hprev : (⟨(⟨2 * k + 1, by omega⟩ : Fin (2 * (k + 1))).val - 1, by omega⟩ :
                  Fin (2 * (k + 1))) = ⟨2 * k, by omega⟩ := Fin.ext rfl
              rw [hprev, hU'_2k]
              congr 1
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hU'_lt ⟨r.val, by omega⟩ (show r.val < 2 * k by omega)]
  rcases hrec (2 ^ (m - 1)) le_rfl with ⟨pairs, U0, V0, hmem, hVe, hVo, hUli, _, hVinj, hP1, hP2⟩
  let eqv : Fin (2 ^ m) ≃ Fin (2 * 2 ^ (m - 1)) :=
    { toFun := fun j ↦ ⟨j.val, by omega⟩
      invFun := fun j ↦ ⟨j.val, by omega⟩
      left_inv := fun j ↦ Fin.ext rfl
      right_inv := fun j ↦ Fin.ext rfl }
  refine ⟨pairs, U0 ∘ eqv, V0 ∘ eqv, hmem, fun t ↦ hVe t, fun t ↦ hVo t,
    hUli.comp eqv eqv.injective, hVinj.comp eqv.injective,
    fun j hj ↦ hP1 (eqv j) hj, fun j hodd h3 ↦ ?_⟩
  rcases hP2 (eqv j) hodd h3 with heq | ⟨coeff, hnz, hcomb⟩
  · exact Or.inl heq
  · exact Or.inr ⟨coeff, hnz, hcomb⟩

/-! ### Lemma 8 (`main.tex:363-383`) -/

/-- `V'`-only structural invariant of the upper-triangular matrix `V' = R₁ V` produced by Lemma 8
(`main.tex:365-370`) and consumed downstream by Lemma 9 (`transform_V'_to_identity`). -/
@[nolint defsWithUnderscore]
def IsVPrimeMatrix {n : ℕ} (M : ℕ) (V' : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  (∀ i j : Fin n, j < i → V' i j = 0) ∧
  (∀ j : Fin n, (M ≤ j.val ∨ j.val % 2 = 0 ∨ j.val = 1) →
    (fun i ↦ V' i j) = Pi.single j (1 : ZMod 2)) ∧
  (∀ j : Fin n, j.val < M → j.val % 2 = 1 → 3 ≤ j.val →
    (fun i ↦ V' i j) = Pi.single j (1 : ZMod 2) ∨
      (V' j j = 0 ∧ V' ⟨j.val - 1, by omega⟩ j = 1 ∧
        ∃ r : Fin n, r.val < j.val - 1 ∧ V' r j = 1))

/-- **Lemma 8 (`main.tex:363-383`)**: augmenting linearly independent `U` (`M` columns, `M ≤ n`)
and `V` satisfying Properties (1)–(2) with the same `n - M` columns to `n × n` matrices `Uaug`
and `Vaug`, and setting `R₁ = Uaug⁻¹`, produces `R₁ * Uaug = 1` (in particular `R₁ *ᵥ U j = e_j`)
and an upper-triangular matrix `V' = R₁ * Vaug` satisfying `IsVPrimeMatrix M V'` and Property (2)
conditioned explicitly on `V j = U j` vs `V j ≠ U j`. -/
theorem construct_R1_upper_triangular {n M : ℕ} (hM : M ≤ n)
    (U V : Fin M → (Fin n → ZMod 2))
    (hUli : LinearIndependent (ZMod 2) U)
    (hP1 : ∀ j : Fin M, j.val % 2 = 0 ∨ j.val = 1 → V j = U j)
    (hP2 : ∀ j : Fin M, j.val % 2 = 1 → 3 ≤ j.val →
      V j = U j ∨ ∃ coeff : Fin (j.val - 1) → ZMod 2, (∃ r, coeff r = 1) ∧
        V j = U ⟨j.val - 1, by omega⟩ +
          ∑ r : Fin (j.val - 1), coeff r • U ⟨r.val, by omega⟩) :
    ∃ (R₁ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
      (Uaug Vaug V' : Matrix (Fin n) (Fin n) (ZMod 2)),
      (∀ j : Fin M, (fun i ↦ Uaug i ⟨j.val, by omega⟩) = U j) ∧
      (∀ j : Fin M, (fun i ↦ Vaug i ⟨j.val, by omega⟩) = V j) ∧
      (∀ j : Fin n, M ≤ j.val → (fun i ↦ Vaug i j) = fun i ↦ Uaug i j) ∧
      (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) * Uaug = 1 ∧
      V' = (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) * Vaug ∧
      (∀ j : Fin M, (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ U j =
        Pi.single ⟨j.val, by omega⟩ (1 : ZMod 2)) ∧
      (∀ j : Fin M, (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ V j =
        fun i ↦ V' i ⟨j.val, by omega⟩) ∧
      IsVPrimeMatrix M V' ∧
      (∀ j : Fin M, j.val % 2 = 1 → 3 ≤ j.val →
        if V j = U j then
          (fun i ↦ V' i ⟨j.val, by omega⟩) = Pi.single ⟨j.val, by omega⟩ (1 : ZMod 2)
        else
          ∃ coeff : Fin (j.val - 1) → ZMod 2, (∃ r, coeff r = 1) ∧
            (fun i ↦ V' i ⟨j.val, by omega⟩) =
              Pi.single ⟨j.val - 1, by omega⟩ (1 : ZMod 2) +
                ∑ r : Fin (j.val - 1), coeff r • Pi.single ⟨r.val, by omega⟩ (1 : ZMod 2)) := by
  rcases extend_linearIndependent_to_gl (n - M) M (by omega) U hUli with ⟨Ufull, hUcol⟩
  let R₁ : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) := Ufull⁻¹
  let Uaug : Matrix (Fin n) (Fin n) (ZMod 2) := Ufull.val
  let Vaug : Matrix (Fin n) (Fin n) (ZMod 2) :=
    Matrix.of fun i j ↦ if hj : j.val < M then V ⟨j.val, hj⟩ i else Uaug i j
  let V' : Matrix (Fin n) (Fin n) (ZMod 2) := (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) * Vaug
  have hUaug_col : ∀ j : Fin M, (fun i ↦ Uaug i ⟨j.val, by omega⟩) = U j := by
    intro j
    ext i
    rw [← hUcol j, Matrix.mulVec_single_one]
    rfl
  have hVaug_lt : ∀ j : Fin M, (fun i ↦ Vaug i ⟨j.val, by omega⟩) = V j := by
    intro j
    ext i
    simp [Vaug, j.isLt]
  have hVaug_ge : ∀ j : Fin n, M ≤ j.val → (fun i ↦ Vaug i j) = fun i ↦ Uaug i j := by
    intro j hj
    have hnot : ¬j.val < M := by omega
    ext i
    simp [Vaug, hnot]
  have hR₁_Uaug : (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) * Uaug = 1 := by
    change (Ufull.inv : Matrix _ _ _) * Ufull.val = 1
    exact Ufull.inv_val
  have hR₁U : ∀ j : Fin M, (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ U j =
      Pi.single ⟨j.val, by omega⟩ (1 : ZMod 2) := by
    intro j
    rw [← hUcol j, Matrix.mulVec_mulVec]
    change ((Ufull.inv : Matrix _ _ _) * Ufull.val) *ᵥ _ = _
    rw [Ufull.inv_val, Matrix.one_mulVec]
  have hV'col_lt : ∀ (j : Fin n) (hj : j.val < M),
      (fun i ↦ V' i j) = (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ V ⟨j.val, hj⟩ := by
    intro j hj
    ext i
    change ((R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) * Vaug) i j = _
    rw [Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct, Vaug, hj]
  have hV'col_ge : ∀ (j : Fin n), M ≤ j.val →
      (fun i ↦ V' i j) = Pi.single j (1 : ZMod 2) := by
    intro j hj
    have hcol : (fun i ↦ V' i j) =
        (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ (fun k ↦ Uaug k j) := by
      ext i
      change ((R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) * Vaug) i j = _
      rw [Matrix.mul_apply]
      have := hVaug_ge j hj
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [congrFun this k]
    have hUcol_j : (fun k ↦ Uaug k j) = Uaug *ᵥ Pi.single j (1 : ZMod 2) := by
      ext k
      rw [Matrix.mulVec_single_one]
      rfl
    rw [hcol, hUcol_j, Matrix.mulVec_mulVec, hR₁_Uaug, Matrix.one_mulVec]
  have hprop1 : ∀ j : Fin n, (M ≤ j.val ∨ j.val % 2 = 0 ∨ j.val = 1) →
      (fun i ↦ V' i j) = Pi.single j (1 : ZMod 2) := by
    intro j hcond
    rcases hcond with hge | h1
    · exact hV'col_ge j hge
    · by_cases hj : j.val < M
      · rw [hV'col_lt j hj, hP1 ⟨j.val, hj⟩ h1, hR₁U ⟨j.val, hj⟩]
      · exact hV'col_ge j (by omega)
  have hprop2 : ∀ j : Fin n, j.val < M → j.val % 2 = 1 → 3 ≤ j.val →
      (fun i ↦ V' i j) = Pi.single j (1 : ZMod 2) ∨
        (V' j j = 0 ∧ V' ⟨j.val - 1, by omega⟩ j = 1 ∧
          ∃ r : Fin n, r.val < j.val - 1 ∧ V' r j = 1) := by
    intro j hj hodd h3
    rw [hV'col_lt j hj]
    rcases hP2 ⟨j.val, hj⟩ hodd h3 with heq | ⟨coeff, ⟨r0, hr0⟩, hcomb⟩
    · left; rw [heq, hR₁U ⟨j.val, hj⟩]
    · right
      have hvec : (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ V ⟨j.val, hj⟩ =
          Pi.single ⟨j.val - 1, by omega⟩ (1 : ZMod 2) +
            ∑ r : Fin (j.val - 1), coeff r • Pi.single ⟨r.val, by omega⟩ (1 : ZMod 2) := by
        rw [hcomb, Matrix.mulVec_add, hR₁U ⟨j.val - 1, by omega⟩]
        congr 1
        change Matrix.mulVecLin (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul]
        exact congrArg (coeff r • ·) (hR₁U ⟨r.val, by omega⟩)
      have hentry : ∀ i : Fin n, V' i j =
          (Pi.single (⟨j.val - 1, by omega⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2) i +
            ∑ r : Fin (j.val - 1),
              coeff r *
                (Pi.single (⟨r.val, by omega⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2) i := by
        intro i
        have hi := congrFun hvec i
        have hv : V' i j = ((R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ V ⟨j.val, hj⟩) i :=
          congrFun (hV'col_lt j hj) i
        rw [hv, hi, Pi.add_apply, Finset.sum_apply]
        rfl
      refine ⟨?_, ?_, ⟨r0.val, by omega⟩, r0.isLt, ?_⟩
      · rw [hentry j]
        have hne1 : j ≠ ⟨j.val - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne1, zero_add]
        apply Finset.sum_eq_zero
        intro r _
        have hner : j ≠ ⟨r.val, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hner, mul_zero]
      · rw [hentry ⟨j.val - 1, by omega⟩, Pi.single_eq_same]
        have hsum0 : ∑ r : Fin (j.val - 1),
            coeff r * (Pi.single (⟨r.val, by omega⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2)
              ⟨j.val - 1, by omega⟩ = 0 := by
          apply Finset.sum_eq_zero
          intro r _
          have hner : (⟨j.val - 1, by omega⟩ : Fin n) ≠ ⟨r.val, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Pi.single_eq_of_ne hner, mul_zero]
        rw [hsum0, add_zero]
      · rw [hentry ⟨r0.val, by omega⟩]
        have hne1 : (⟨r0.val, by omega⟩ : Fin n) ≠ ⟨j.val - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne1, zero_add, Finset.sum_eq_single r0]
        · rw [hr0, Pi.single_eq_same, one_mul]
        · intro r _ hrr0
          have hner : (⟨r0.val, by omega⟩ : Fin n) ≠ ⟨r.val, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; exact hrr0 (Fin.ext this.symm)
          rw [Pi.single_eq_of_ne hner, mul_zero]
        · intro hr0'; exact False.elim (hr0' (Finset.mem_univ r0))
  have hupper : ∀ i j : Fin n, j < i → V' i j = 0 := by
    intro i j hji
    by_cases hcond : M ≤ j.val ∨ j.val % 2 = 0 ∨ j.val = 1
    · have hc := congrFun (hprop1 j hcond) i
      rw [hc, Pi.single_eq_of_ne (ne_of_gt hji)]
    · have hj : j.val < M := by omega
      have hodd : j.val % 2 = 1 := by omega
      have h3 : 3 ≤ j.val := by omega
      rcases hP2 ⟨j.val, hj⟩ hodd h3 with heq | ⟨coeff, _, hcomb⟩
      · have hc : V' i j =
            (Pi.single (⟨j.val, by omega⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2) i := by
          have h1 := congrFun (hV'col_lt j hj) i
          rw [heq, hR₁U ⟨j.val, hj⟩] at h1
          exact h1
        rw [hc, Pi.single_eq_of_ne (ne_of_gt hji)]
      · have hv : V' i j = ((R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ V ⟨j.val, hj⟩) i :=
          congrFun (hV'col_lt j hj) i
        rw [hv, hcomb, Matrix.mulVec_add, hR₁U ⟨j.val - 1, by omega⟩, Pi.add_apply]
        have hne1 : i ≠ ⟨j.val - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne1, zero_add]
        have hsum : ((R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
            (∑ r : Fin (j.val - 1), coeff r • U ⟨r.val, by omega⟩)) i =
            ∑ r : Fin (j.val - 1),
              coeff r *
                (Pi.single (⟨r.val, by omega⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2) i := by
          change (Matrix.mulVecLin (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) _) i = _
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul]
          exact congrFun (congrArg (coeff r • ·) (hR₁U ⟨r.val, by omega⟩)) i
        rw [hsum]
        apply Finset.sum_eq_zero
        intro r _
        have hner : i ≠ ⟨r.val, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Pi.single_eq_of_ne hner, mul_zero]
  have hprop2_cond : ∀ j : Fin M, j.val % 2 = 1 → 3 ≤ j.val →
      if V j = U j then
        (fun i ↦ V' i ⟨j.val, by omega⟩) = Pi.single ⟨j.val, by omega⟩ (1 : ZMod 2)
      else
        ∃ coeff : Fin (j.val - 1) → ZMod 2, (∃ r, coeff r = 1) ∧
          (fun i ↦ V' i ⟨j.val, by omega⟩) =
            Pi.single ⟨j.val - 1, by omega⟩ (1 : ZMod 2) +
              ∑ r : Fin (j.val - 1), coeff r • Pi.single ⟨r.val, by omega⟩ (1 : ZMod 2) := by
    intro j hodd h3
    split_ifs with heq
    · rw [hV'col_lt ⟨j.val, by omega⟩ j.isLt, heq, hR₁U j]
    · rcases hP2 j hodd h3 with hvu | ⟨coeff, hnz, hcomb⟩
      · exact False.elim (heq hvu)
      · refine ⟨coeff, hnz, ?_⟩
        rw [hV'col_lt ⟨j.val, by omega⟩ j.isLt, hcomb, Matrix.mulVec_add,
          hR₁U ⟨j.val - 1, by omega⟩]
        congr 1
        change Matrix.mulVecLin (R₁ : Matrix (Fin n) (Fin n) (ZMod 2)) _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul]
        exact congrArg (coeff r • ·) (hR₁U ⟨r.val, by omega⟩)
  refine ⟨R₁, Uaug, Vaug, V', hUaug_col, hVaug_lt, hVaug_ge, hR₁_Uaug, rfl, hR₁U,
    fun j ↦ (hV'col_lt ⟨j.val, by omega⟩ j.isLt).symm, ⟨hupper, hprop1, hprop2⟩, hprop2_cond⟩

/-! ### Lemma 9 (`main.tex:385-404`) -/

private lemma toffoli_sweep_V' {n M : ℕ} (hM : M ≤ n) (V' : Matrix (Fin n) (Fin n) (ZMod 2))
    (hV' : IsVPrimeMatrix M V') :
    ∀ k : ℕ, k ≤ M →
      ∃ (C : Circuit n) (p : Equiv.Perm (Fin n → Bool))
        (W : Matrix (Fin n) (Fin n) (ZMod 2)),
        C.IsOver mainCoreGateLibrary ∧
        C.length ≤ 5 * k ∧
        ComputesPerm C p ∧
        (∀ j : Fin n, bitVecEquiv n (p ((bitVecEquiv n).symm (fun i ↦ V' i j))) = fun i ↦ W i j) ∧
        (∀ i j : Fin n, j < i → W i j = 0) ∧
        (∀ j : Fin n, j.val < k → W j j = 1) ∧
        (∀ j : Fin n, (M ≤ j.val ∨ j.val % 2 = 0 ∨ j.val = 1) →
          (fun i ↦ W i j) = Pi.single j (1 : ZMod 2)) ∧
        (∀ j : Fin n, k ≤ j.val → j.val < M → j.val % 2 = 1 → 3 ≤ j.val →
          (fun i ↦ W i j) = Pi.single j (1 : ZMod 2) ∨
            (W j j = 0 ∧ W ⟨j.val - 1, by omega⟩ j = 1 ∧
              ∃ r : Fin n, r.val < j.val - 1 ∧ W r j = 1)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], 1, V', fun _ h ↦ False.elim (List.not_mem_nil h), Nat.zero_le _,
      computesPerm_nil n, fun j ↦ by simp, hV'.1, fun j hj ↦ by omega, hV'.2.1,
      fun j _ hjM hodd h3 ↦ hV'.2.2 j hjM hodd h3⟩
  | succ k ih =>
    intro hkM
    rcases ih (by omega) with ⟨C, p, W, hL, hlen, hcomp, hcol, hup, hdiag, hP1, hP2⟩
    let t : Fin n := ⟨k, by omega⟩
    by_cases hWt : W t t = 1
    · refine ⟨C, p, W, hL, by omega, hcomp, hcol, hup, fun j hj ↦ ?_, hP1,
        fun j hjk hjM hodd h3 ↦ hP2 j (by omega) hjM hodd h3⟩
      by_cases hjk : j.val < k
      · exact hdiag j hjk
      · have hjt : j = t := Fin.ext (by dsimp only [t]; omega)
        rw [hjt]; exact hWt
    · have ht_odd : k % 2 = 1 := by
        by_contra heven
        have h1 : (fun i ↦ W i t) = Pi.single t (1 : ZMod 2) :=
          hP1 t (Or.inr (Or.inl (by dsimp only [t]; omega)))
        exact hWt (by simpa using congrFun h1 t)
      have ht_ge3 : 3 ≤ k := by
        by_contra hlt3
        have hk1 : k = 1 := by omega
        have h1 : (fun i ↦ W i t) = Pi.single t (1 : ZMod 2) :=
          hP1 t (Or.inr (Or.inr (by dsimp only [t]; omega)))
        exact hWt (by simpa using congrFun h1 t)
      have hcase := hP2 t le_rfl (by dsimp only [t]; omega) ht_odd ht_ge3
      have hstruct : W t t = 0 ∧ W ⟨k - 1, by omega⟩ t = 1 ∧
          ∃ r : Fin n, r.val < k - 1 ∧ W r t = 1 := by
        rcases hcase with heq | hst
        · exact False.elim (hWt (by simpa using congrFun heq t))
        · exact hst
      rcases hstruct with ⟨hWtt0, hWprev1, r, hr_lt, hWr1⟩
      let c2 : Fin n := ⟨k - 1, by omega⟩
      have hrc2 : r ≠ c2 := fun h ↦ by
        have h' : r.val = k - 1 := congrArg Fin.val h; omega
      have hrt : r ≠ t := fun h ↦ by
        have h' : r.val = k := congrArg Fin.val h; omega
      have hc2t : c2 ≠ t := fun h ↦ by
        have h' : k - 1 = k := congrArg Fin.val h; omega
      let G := toffoliCircuitMain r c2 t hrc2 hrt hc2t
      let g := toffoliPerm r c2 t hrt hc2t
      have hLG : G.IsOver mainCoreGateLibrary :=
        toffoliCircuitMain_isOver_mainCore r c2 t hrc2 hrt hc2t
      have hlenG : G.length = 5 := (toffoli_main_synthesis r c2 t hrc2 hrt hc2t).2.1
      have hcompG : ComputesPerm G g := (toffoli_main_synthesis r c2 t hrc2 hrt hc2t).2.2
      let W' : Matrix (Fin n) (Fin n) (ZMod 2) :=
        Matrix.of fun i j ↦
          if i = t then W t j + W r j * W c2 j else W i j
      have htoff_vec : ∀ v : Fin n → ZMod 2,
          bitVecEquiv n (g ((bitVecEquiv n).symm v)) =
            fun i ↦ if i = t then v t + v r * v c2 else v i := by
        intro v
        have h0s : boolEquivZMod2.symm 0 = false := by
          rw [← boolEquivZMod2_false, Equiv.symm_apply_apply]
        have h1s : boolEquivZMod2.symm 1 = true := by
          rw [← boolEquivZMod2_true, Equiv.symm_apply_apply]
        ext i
        rw [bitVecEquiv_apply, toffoliPerm_apply]
        by_cases hit : i = t
        · subst i
          simp only [Function.update_self, ↓reduceIte, boolEquivZMod2_xor, bitVecEquiv_symm_apply,
            Equiv.apply_symm_apply]
          congr 1
          rcases zmod2_eq_zero_or_one (v r) with hr | hr <;>
            rcases zmod2_eq_zero_or_one (v c2) with hc | hc <;>
            simp [hr, hc, h0s, h1s, boolEquivZMod2_false, boolEquivZMod2_true]
        · simp only [Function.update_of_ne hit, hit, ↓reduceIte, bitVecEquiv_symm_apply,
            Equiv.apply_symm_apply]
      have hcol' : ∀ j : Fin n,
          bitVecEquiv n ((g * p) ((bitVecEquiv n).symm (fun i ↦ V' i j))) = fun i ↦ W' i j := by
        intro j
        change bitVecEquiv n (g (p ((bitVecEquiv n).symm (fun i ↦ V' i j)))) = _
        have hpeq : p ((bitVecEquiv n).symm (fun i ↦ V' i j)) =
            (bitVecEquiv n).symm (fun i ↦ W i j) := by
          apply (bitVecEquiv n).injective
          rw [Equiv.apply_symm_apply, hcol j]
        rw [hpeq, htoff_vec]
        rfl
      have hfix_lt : ∀ j : Fin n, j.val < k → (fun i ↦ W' i j) = fun i ↦ W i j := by
        intro j hj
        ext i
        change (if i = t then W t j + W r j * W c2 j else W i j) = W i j
        split_ifs with hit
        · subst i
          by_cases hjeq : j = c2
          · subst j
            have h1 : (fun s ↦ W s c2) = Pi.single c2 (1 : ZMod 2) :=
              hP1 c2 (Or.inr (Or.inl (by dsimp only [c2]; omega)))
            have hWr : W r c2 = 0 := by
              rw [congrFun h1 r, Pi.single_eq_of_ne hrc2]
            rw [hWr, zero_mul, add_zero]
          · have hlt : j < c2 := by
              have hne : j.val ≠ k - 1 := fun h ↦ hjeq (Fin.ext h)
              change j.val < k - 1; omega
            rw [hup c2 j hlt, mul_zero, add_zero]
        · rfl
      refine ⟨C ++ G, g * p, W', isOver_append hL hLG, by rw [List.length_append, hlenG]; omega,
        hcomp.append hcompG, hcol', ?_, ?_, ?_, ?_⟩
      · intro i j hji
        by_cases hjk : j.val < k
        · rw [congrFun (hfix_lt j hjk) i]
          exact hup i j hji
        · have hit : i ≠ t := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [t] at this; omega
          change (if i = t then W t j + W r j * W c2 j else W i j) = 0
          simp only [hit, ↓reduceIte]
          exact hup i j hji
      · intro j hj
        by_cases hjk : j.val < k
        · rw [congrFun (hfix_lt j hjk) j]
          exact hdiag j hjk
        · have hjt : j = t := Fin.ext (by dsimp only [t]; omega)
          rw [hjt]
          change (if t = t then W t t + W r t * W c2 t else W t t) = 1
          simp only [↓reduceIte]
          rw [hWtt0, hWr1, hWprev1]
          norm_num
      · intro j hcond
        have h1 := hP1 j hcond
        ext i
        change (if i = t then W t j + W r j * W c2 j else W i j) =
          (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) i
        split_ifs with hit
        · subst i
          have h0 : W r j * W c2 j = 0 := by
            by_cases hjr : j = r
            · subst j
              rw [congrFun h1 c2, Pi.single_eq_of_ne hrc2.symm, mul_zero]
            · rw [congrFun h1 r, Pi.single_eq_of_ne (Ne.symm hjr), zero_mul]
          rw [h0, add_zero, congrFun h1 t]
        · exact congrFun h1 i
      · intro j hjk hjM hodd h3
        rcases hP2 j (by omega) hjM hodd h3 with heq | ⟨hWjj0, hWjprev1, r', hr'lt, hWr'1⟩
        · left
          ext i
          change (if i = t then W t j + W r j * W c2 j else W i j) =
            (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) i
          split_ifs with hit
          · subst i
            have hjr : r ≠ j := fun h ↦ by
              have := congrArg Fin.val h; omega
            rw [congrFun heq r, Pi.single_eq_of_ne hjr, zero_mul, add_zero, congrFun heq t]
          · exact congrFun heq i
        · right
          have hjt2 : k + 2 ≤ j.val := by omega
          have hjt : j ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp only [t] at this; omega
          have hjprev_ne : (⟨j.val - 1, by omega⟩ : Fin n) ≠ t := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [t] at this; omega
          refine ⟨?_, ?_, ?_⟩
          · change (if j = t then _ else W j j) = 0
            simp only [hjt, ↓reduceIte, hWjj0]
          · change (if (⟨j.val - 1, by omega⟩ : Fin n) = t then _
              else W ⟨j.val - 1, by omega⟩ j) = 1
            simp only [hjprev_ne, ↓reduceIte, hWjprev1]
          · by_cases hrt' : r' = t
            · subst r'
              by_cases hfire : W r j * W c2 j = 1
              · have hc2_1 : W c2 j = 1 := by
                  rcases zmod2_eq_zero_or_one (W c2 j) with h0 | h1
                  · rw [h0, mul_zero] at hfire; exact absurd hfire (by decide)
                  · exact h1
                refine ⟨c2, by dsimp only [c2]; omega, ?_⟩
                change (if c2 = t then _ else W c2 j) = 1
                simp only [hc2t, ↓reduceIte, hc2_1]
              · have h0 : W r j * W c2 j = 0 := by
                  rcases zmod2_eq_zero_or_one (W r j * W c2 j) with h | h
                  · exact h
                  · exact False.elim (hfire h)
                refine ⟨t, by dsimp only [t]; omega, ?_⟩
                change (if t = t then W t j + W r j * W c2 j else W t j) = 1
                simp only [↓reduceIte, h0, add_zero, hWr'1]
            · refine ⟨r', hr'lt, ?_⟩
              change (if r' = t then _ else W r' j) = 1
              simp only [hrt', ↓reduceIte, hWr'1]

/-- **Lemma 9 (`main.tex:385-404`)**: there exists a universal constant `C > 0`
such that for all `n ≥ 2`, `M ≤ n`, and any `V'` satisfying `IsVPrimeMatrix M V'`, there is a
circuit over `mainCoreGateLibrary` of length at most `C * (n ^ 2 / Real.log n)` transforming each
column `j` of `V'` into `stdBasisBitVec j`. -/
theorem transform_V'_to_identity :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ), 2 ≤ n → M ≤ n →
      ∀ (V' : Matrix (Fin n) (Fin n) (ZMod 2)), IsVPrimeMatrix M V' →
        ∃ (circ : Circuit n) (p : Equiv.Perm (Fin n → Bool)),
          circ.IsOver mainCoreGateLibrary ∧
          (circ.length : ℝ) ≤ C * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) ∧
          ComputesPerm circ p ∧
          ∀ j : Fin n, p ((bitVecEquiv n).symm (fun i ↦ V' i j)) = stdBasisBitVec j := by
  rcases patel_markov_hayes_gl with ⟨Cpmh, hCpmh_pos, hpmh⟩
  refine ⟨Cpmh + 5, by linarith, fun n M hn hM V' hV' ↦ ?_⟩
  rcases toffoli_sweep_V' hM V' hV' M le_rfl with
    ⟨C1, p1, W, hL1, hlen1, hcomp1, hcol1, hupW, hdiagW, hP1W, _⟩
  have hdiag_all : ∀ j : Fin n, W j j = 1 := by
    intro j
    by_cases hj : j.val < M
    · exact hdiagW j hj
    · have h1 := congrFun (hP1W j (Or.inl (by omega))) j
      simpa using h1
  rcases unitUpperTri_toGL W hupW hdiag_all with ⟨Wgl, hWgl⟩
  rcases hpmh n hn Wgl⁻¹ with ⟨C2, hL2, hcomp2, hlen2⟩
  have hL2' : C2.IsOver mainCoreGateLibrary :=
    isOver_mono (by intro g hg; rw [Set.mem_singleton_iff.mp hg]; simp [mainCoreGateLibrary]) hL2
  refine ⟨C1 ++ C2, permOfGL Wgl⁻¹ * p1, isOver_append hL1 hL2', ?_, hcomp1.append hcomp2, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hn_pos
      linarith
    have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      nlinarith
    have h1R : (C1.length : ℝ) ≤ 5 * (n : ℝ) := by
      have : C1.length ≤ 5 * n := by omega
      exact_mod_cast this
    rw [List.length_append, Nat.cast_add]
    calc (C1.length : ℝ) + (C2.length : ℝ)
        ≤ 5 * (n : ℝ) + Cpmh * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by linarith
      _ ≤ 5 * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) + Cpmh * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by
          gcongr
      _ = (Cpmh + 5) * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by ring
  · intro j
    change permOfGL Wgl⁻¹ (p1 ((bitVecEquiv n).symm (fun i ↦ V' i j))) = stdBasisBitVec j
    apply (bitVecEquiv n).injective
    rw [bitVecEquiv_permOfGL, hcol1 j, bitVecEquiv_stdBasisBitVec]
    have hWcol : (fun i ↦ W i j) = (Wgl : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ Pi.single j 1 := by
      ext i
      rw [hWgl, Matrix.mulVec_single_one]
      rfl
    rw [hWcol, Matrix.mulVec_mulVec]
    change ((Wgl.inv : Matrix _ _ _) * Wgl.val) *ᵥ Pi.single j 1 = Pi.single j 1
    rw [Wgl.inv_val, Matrix.one_mulVec]

/-! ### Lemma 10 (`main.tex:408-414`) -/

/-- **Lemma 10 (`main.tex:408-414`)**: there exists a universal constant `C > 0`
such that for all `n ≥ 4`, `m = Nat.log 2 n - 1`, and any `n`-bit permutation `f` with
`|S_P| > 2^{n/2 - 1}`, we can select `2^{m-1}` pairs `(i_t, f i_t)` from `S_P` (all `2^m` elements
pairwise distinct) and construct a circuit `Pe` over `mainCoreGateLibrary` of length at most
`C * (n ^ 2 / Real.log n)` computing a permutation `pe` with `pe (i_t) = e_{2t}` and
`pe (f i_t) = e_{2t+1}`. -/
theorem construct_Pe_circuit :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 4 ≤ n),
      let m := Nat.log 2 n - 1
      ∀ (f : Equiv.Perm (Fin n → Bool)),
        2 ^ (n / 2 - 1) < (changedSet f).card →
        ∃ (pairs : Fin (2 ^ (m - 1)) → (Fin n → Bool))
          (Pe : Circuit n) (pe : Equiv.Perm (Fin n → Bool)),
          (∀ t, pairs t ∈ changedSet f) ∧
          (∀ t₁ t₂, pairs t₁ ≠ f (pairs t₂)) ∧
          Function.Injective pairs ∧
          Pe.IsOver mainCoreGateLibrary ∧
          (Pe.length : ℝ) ≤ C * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) ∧
          ComputesPerm Pe pe ∧
          (∀ t : Fin (2 ^ (m - 1)),
            pe (pairs t) = stdBasisBitVec ⟨2 * t.val, by
              have hlog2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
              have hm1 : 1 ≤ m := by dsimp only [m]; omega
              have h2m_le : 2 ^ m ≤ n / 2 := by
                have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
                have hsp : 2 ^ Nat.log 2 n = 2 * 2 ^ m := by
                  have : Nat.log 2 n = m + 1 := by dsimp only [m]; omega
                  rw [this, pow_succ']
                omega
              have h2m_eq : 2 * 2 ^ (m - 1) = 2 ^ m := by
                have : m = (m - 1) + 1 := by omega
                conv_rhs => rw [this, pow_succ']
              have ht := t.isLt
              omega⟩) ∧
          (∀ t : Fin (2 ^ (m - 1)),
            pe (f (pairs t)) = stdBasisBitVec ⟨2 * t.val + 1, by
              have hlog2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
              have hm1 : 1 ≤ m := by dsimp only [m]; omega
              have h2m_le : 2 ^ m ≤ n / 2 := by
                have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
                have hsp : 2 ^ Nat.log 2 n = 2 * 2 ^ m := by
                  have : Nat.log 2 n = m + 1 := by dsimp only [m]; omega
                  rw [this, pow_succ']
                omega
              have h2m_eq : 2 * 2 ^ (m - 1) = 2 ^ m := by
                have : m = (m - 1) + 1 := by omega
                conv_rhs => rw [this, pow_succ']
              have ht := t.isLt
              omega⟩) := by
  rcases patel_markov_hayes_gl with ⟨Cpmh, hCpmh_pos, hpmh⟩
  rcases transform_V'_to_identity with ⟨C8, hC8_pos, hlem8⟩
  refine ⟨Cpmh + C8, by linarith, fun n hn f hcard ↦ ?_⟩
  have hlog2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hm1 : 1 ≤ Nat.log 2 n - 1 := by omega
  have h2m_le : 2 ^ (Nat.log 2 n - 1) ≤ n / 2 := by
    have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hsp : 2 ^ Nat.log 2 n = 2 * 2 ^ (Nat.log 2 n - 1) := by
      have : Nat.log 2 n = (Nat.log 2 n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  have h2m_eq : 2 * 2 ^ (Nat.log 2 n - 1 - 1) = 2 ^ (Nat.log 2 n - 1) := by
    have : Nat.log 2 n - 1 = (Nat.log 2 n - 1 - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  rcases select_uv_matrices hn f hcard with
    ⟨pairs, U, V, hmem, hVe, hVo, hUli, hVinj, hP1, hP2⟩
  rcases construct_R1_upper_triangular (by omega : 2 ^ (Nat.log 2 n - 1) ≤ n) U V hUli hP1 hP2
    with ⟨R₁, _, _, V', _, _, _, _, _, _, hR₁V, hV', _⟩
  rcases hpmh n (by omega) R₁ with ⟨C1, hL1, hcomp1, hlen1⟩
  rcases hlem8 n (2 ^ (Nat.log 2 n - 1)) (by omega) (by omega) V' hV' with
    ⟨C2, p2, hL2, hlen2, hcomp2, hp2⟩
  have hL1' : C1.IsOver mainCoreGateLibrary :=
    isOver_mono (by intro g hg; rw [Set.mem_singleton_iff.mp hg]; simp [mainCoreGateLibrary]) hL1
  refine ⟨pairs, C1 ++ C2, p2 * permOfGL R₁, hmem, ?_, ?_,
    isOver_append hL1' hL2, ?_, hcomp1.append hcomp2, ?_, ?_⟩
  · intro t₁ t₂ heq
    have ht1 := t₁.isLt; have ht2 := t₂.isLt
    have h1 : V ⟨2 * t₁.val, by omega⟩ = V ⟨2 * t₂.val + 1, by omega⟩ := by
      rw [hVe t₁, hVo t₂, heq]
    have hidx := congrArg Fin.val (hVinj h1)
    dsimp at hidx
    omega
  · intro t₁ t₂ heq
    have ht1 := t₁.isLt; have ht2 := t₂.isLt
    have h1 : V ⟨2 * t₁.val, by omega⟩ = V ⟨2 * t₂.val, by omega⟩ := by
      rw [hVe t₁, hVe t₂, heq]
    have hidx := congrArg Fin.val (hVinj h1)
    dsimp at hidx
    exact Fin.ext (by omega)
  · rw [List.length_append, Nat.cast_add]
    linarith
  · intro t
    have ht := t.isLt
    change p2 (permOfGL R₁ (pairs t)) = stdBasisBitVec ⟨2 * t.val, by omega⟩
    have h1 : permOfGL R₁ (pairs t) =
        (bitVecEquiv n).symm (fun i ↦ V' i ⟨2 * t.val, by omega⟩) := by
      apply (bitVecEquiv n).injective
      rw [bitVecEquiv_permOfGL, Equiv.apply_symm_apply, ← hVe t, hR₁V ⟨2 * t.val, by omega⟩]
    rw [h1, hp2 ⟨2 * t.val, by omega⟩]
  · intro t
    have ht := t.isLt
    change p2 (permOfGL R₁ (f (pairs t))) = stdBasisBitVec ⟨2 * t.val + 1, by omega⟩
    have h1 : permOfGL R₁ (f (pairs t)) =
        (bitVecEquiv n).symm (fun i ↦ V' i ⟨2 * t.val + 1, by omega⟩) := by
      apply (bitVecEquiv n).injective
      rw [bitVecEquiv_permOfGL, Equiv.apply_symm_apply, ← hVo t, hR₁V ⟨2 * t.val + 1, by omega⟩]
    rw [h1, hp2 ⟨2 * t.val + 1, by omega⟩]

end

end Papers.arxiv_2302_06074
