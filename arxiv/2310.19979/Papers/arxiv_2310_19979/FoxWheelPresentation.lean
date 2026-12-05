module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19979.WheelArcRelations

/-!
# Presentation of the Reduced Fox Coloring Group of `wheelDiagram n`

Constructs the explicit `ℤ`-linear isomorphism `reducedFoxColoringGroupWheelEquivCokernel`
between `ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn)` (`1 ≤ n`) and the
row-relation cokernel `(Fin 2 → ℤ) ⧸ LinearMap.range (foxMatrix n)ᵀ.mulVecLin` (Lemma 2.7).
-/

@[expose] public section

namespace Papers.arxiv_2310_19979

open TauCeti TauCeti.BraidGroup TauCeti.PDCode

/-- Row space of `foxMatrix n` in `Fin 2 → ℤ`. -/
def foxRowSpace (n : ℕ) : Submodule ℤ (Fin 2 → ℤ) :=
  Submodule.span ℤ (Set.range (foxMatrix n))

/-- The row-relation cokernel `(Fin 2 → ℤ) ⧸ span(rows of foxMatrix n)`. -/
abbrev FoxMatrixCokernel (n : ℕ) : Type :=
  (Fin 2 → ℤ) ⧸ foxRowSpace n

/-- Quotient projection `(Fin 2 → ℤ) →ₗ[ℤ] FoxMatrixCokernel n`. -/
def foxCokernelMk (n : ℕ) : (Fin 2 → ℤ) →ₗ[ℤ] FoxMatrixCokernel n :=
  (foxRowSpace n).mkQ

theorem foxCokernelMk_row0 (n : ℕ) : foxCokernelMk n ![foxPx n, foxPy n] = 0 := by
  rw [foxCokernelMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hr : ![foxPx n, foxPy n] = foxMatrix n 0 := by
    ext j; fin_cases j <;> simp [← foxRelationMatrix_eq_foxMatrix]
  rw [hr]
  exact Submodule.subset_span ⟨0, rfl⟩

theorem foxCokernelMk_row1 (n : ℕ) : foxCokernelMk n ![foxQx n, foxQy n] = 0 := by
  rw [foxCokernelMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hr : ![foxQx n, foxQy n] = foxMatrix n 1 := by
    ext j; fin_cases j <;> simp [← foxRelationMatrix_eq_foxMatrix]
  rw [hr]
  exact Submodule.subset_span ⟨1, rfl⟩

/-- Step-`k` image of strand `0` in `FoxMatrixCokernel n` with `y₀ = 0`. -/
def wheelCokernelX (n : ℕ) (k : ℕ) : FoxMatrixCokernel n :=
  foxCokernelMk n ![-1, 0] -
    (foxPx k • (-foxCokernelMk n ![-1, 0]) + foxPy k • foxCokernelMk n ![0, 1])

/-- Step-`k` image of strand `2` in `FoxMatrixCokernel n` with `y₀ = 0`. -/
def wheelCokernelZ (n : ℕ) (k : ℕ) : FoxMatrixCokernel n :=
  foxCokernelMk n ![0, 1] +
    (foxQx k • (-foxCokernelMk n ![-1, 0]) + foxQy k • foxCokernelMk n ![0, 1])

/-- Step-`k` image of strand `1` in `FoxMatrixCokernel n` with `y₀ = 0`. -/
def wheelCokernelY (n : ℕ) (k : ℕ) : FoxMatrixCokernel n :=
  if k = 0 then 0 else wheelCokernelZ n (k - 1)

theorem wheelCokernelX_succ (n k : ℕ) :
    wheelCokernelX n (k + 1) = (2 : ℤ) • wheelCokernelX n k - wheelCokernelY n k := by
  simp only [wheelCokernelX, wheelCokernelY, wheelCokernelZ, foxPx_succ_step, foxPy_succ_step]
  cases k with
  | zero =>
    simp only [↓reduceIte, foxPx_zero, foxPy_zero, foxQx_zero, foxQy_zero, zero_smul, add_zero,
      sub_zero, one_smul, zero_add]
    abel
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, foxQx_succ_step, foxQy_succ_step,
      foxPx_succ_step, foxPy_succ_step, add_zsmul, one_zsmul, two_zsmul, zsmul_add, zsmul_sub,
      zsmul_neg]
    abel

theorem wheelCokernelZ_succ (n k : ℕ) :
    wheelCokernelZ n (k + 1) = (2 : ℤ) • wheelCokernelZ n k - wheelCokernelX n k := by
  simp only [wheelCokernelX, wheelCokernelZ, foxQx_succ_step, foxQy_succ_step, foxPx_succ_step,
    foxPy_succ_step, add_zsmul, one_zsmul, two_zsmul, zsmul_add, zsmul_neg]
  abel

theorem wheelCokernelX_eq_zero (n : ℕ) : wheelCokernelX n n = wheelCokernelX n 0 := by
  have hrow : -(foxPx n • foxCokernelMk n ![-1, 0]) + foxPy n • foxCokernelMk n ![0, 1] = 0 := by
    rw [← smul_neg, ← map_neg, ← map_smul, ← map_smul, ← map_add]
    convert foxCokernelMk_row0 n using 2
    ext i; fin_cases i <;> simp
  simp [wheelCokernelX, hrow]

theorem wheelCokernelZ_eq_zero (n : ℕ) : wheelCokernelZ n n = wheelCokernelZ n 0 := by
  have hrow : -(foxQx n • foxCokernelMk n ![-1, 0]) + foxQy n • foxCokernelMk n ![0, 1] = 0 := by
    rw [← smul_neg, ← map_neg, ← map_smul, ← map_smul, ← map_add]
    convert foxCokernelMk_row1 n using 2
    ext i; fin_cases i <;> simp
  simp [wheelCokernelZ, hrow]

theorem wheelCokernelY_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    wheelCokernelY n n = wheelCokernelY n 0 := by
  have hn0 : n ≠ 0 := by omega
  simp only [wheelCokernelY, hn0, ↓reduceIte, wheelCokernelZ]
  have hdiff : foxCokernelMk n ![0, 1] +
      (foxQx (n - 1) • (-foxCokernelMk n ![-1, 0]) +
        foxQy (n - 1) • foxCokernelMk n ![0, 1]) =
      foxCokernelMk n ![foxQx n, foxQy n] - foxCokernelMk n ![foxPx n, foxPy n] := by
    rw [← map_neg, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_sub]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    ext i
    fin_cases i <;>
      simp [foxPx_succ_step, foxPy_succ_step, foxQx_succ_step, foxQy_succ_step]; ring
  rw [hdiff, foxCokernelMk_row1, foxCokernelMk_row0, sub_zero]

theorem wheelCokernel_add_n {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    wheelCokernelX n (r + n) = wheelCokernelX n r ∧
      wheelCokernelY n (r + n) = wheelCokernelY n r ∧
      wheelCokernelZ n (r + n) = wheelCokernelZ n r := by
  induction r with
  | zero =>
    simpa using ⟨wheelCokernelX_eq_zero n, wheelCokernelY_eq_zero hn, wheelCokernelZ_eq_zero n⟩
  | succ m ih =>
    rcases ih with ⟨ihx, ihy, ihz⟩
    have hm1 : m + 1 + n = (m + n) + 1 := by omega
    rw [hm1]
    refine ⟨?_, ?_, ?_⟩
    · rw [wheelCokernelX_succ, wheelCokernelX_succ, ihx, ihy]
    · simp only [wheelCokernelY, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, ihz]
    · rw [wheelCokernelZ_succ, wheelCokernelZ_succ, ihz, ihx]

theorem wheelCokernel_mod {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    wheelCokernelX n (m % n) = wheelCokernelX n m ∧
      wheelCokernelY n (m % n) = wheelCokernelY n m ∧
      wheelCokernelZ n (m % n) = wheelCokernelZ n m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hlt : m < n
    · rw [Nat.mod_eq_of_lt hlt]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + n := ⟨m - n, by omega⟩
      have hmod : (r + n) % n = r % n := Nat.add_mod_right r n
      rw [hmod]
      rcases ih r (by omega) with ⟨ihx, ihy, ihz⟩
      rcases wheelCokernel_add_n hn r with ⟨ax, ay, az⟩
      exact ⟨ihx.trans ax.symm, ihy.trans ay.symm, ihz.trans az.symm⟩

theorem wheelCokernelX_mod {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    wheelCokernelX n ((k + 1) % n) = (2 : ℤ) • wheelCokernelX n k - wheelCokernelY n k := by
  rw [(wheelCokernel_mod hn (k + 1)).1, wheelCokernelX_succ]

theorem wheelCokernelY_mod {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    wheelCokernelY n ((k + 1) % n) = wheelCokernelZ n k := by
  rw [(wheelCokernel_mod hn (k + 1)).2.1]
  simp [wheelCokernelY]

theorem wheelCokernelZ_mod {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    wheelCokernelZ n ((k + 1) % n) = (2 : ℤ) • wheelCokernelZ n k - wheelCokernelX n k := by
  rw [(wheelCokernel_mod hn (k + 1)).2.2, wheelCokernelZ_succ]

/-- Assignment of half-edge generators of `wheelDiagram n` to `FoxMatrixCokernel n`. -/
def wheelFoxCokernelSlotVal (n : ℕ) (i : Fin (wheelBraidWord n).length) (s : Fin 4) :
    FoxMatrixCokernel n :=
  let k := i.1 / 2
  if i.1 % 2 = 0 then
    ![wheelCokernelY n k, wheelCokernelX n k,
      (2 : ℤ) • wheelCokernelX n k - wheelCokernelY n k, wheelCokernelX n k] s
  else
    ![wheelCokernelZ n k, (2 : ℤ) • wheelCokernelZ n k - wheelCokernelX n k,
      wheelCokernelZ n k, wheelCokernelX n k] s

/-- Generator assignment `FoxGen (wheelDiagram n).toPDCode → FoxMatrixCokernel n`. -/
def wheelFoxCokernelVal {n : ℕ} (hn : 1 ≤ n) :
    FoxGen (wheelDiagram n).toPDCode → FoxMatrixCokernel n :=
  Sum.elim
    (fun h ↦
      let p := (crossingSlotEquiv _).symm h
      wheelFoxCokernelSlotVal n p.1 p.2)
    (fun c ↦
      have hc : c.1 < 0 := crossinglessComponentCount_wheelDiagram hn ▸ c.isLt
      absurd hc (by omega))

theorem wheelFoxCokernelVal_crossingSlotEquiv {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (wheelBraidWord n).length) (s : Fin 4) :
    wheelFoxCokernelVal hn (.inl (crossingSlotEquiv _ (i, s))) =
      wheelFoxCokernelSlotVal n i s := by
  dsimp only [wheelFoxCokernelVal, Sum.elim_inl]
  rw [Equiv.symm_apply_apply]

theorem wheelFoxCokernelVal_edgePair_outgoing {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (wheelBraidWord n).length) (s : Fin 4) (hs : s = 1 ∨ s = 2) :
    wheelFoxCokernelVal hn
      (.inl ((wheelDiagram n).toPDCode.edgePair.val (crossingSlotEquiv _ (i, s)))) =
      wheelFoxCokernelVal hn (.inl (crossingSlotEquiv _ (i, s))) := by
  have hi2n : i.1 < 2 * n := length_wheelBraidWord n ▸ i.2
  have hparity : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
  rcases hparity with heven | hodd
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k := ⟨i.1 / 2, by omega⟩
    have hkn : k < n := by omega
    have hkmod_lt : (k + 1) % n < n := Nat.mod_lt (k + 1) (by omega)
    have hdiv : i.1 / 2 = k := by omega
    have hletter := wheelBraidWord_getElem_even (n := n) hkn
    have hle : (wheelBraidWord n)[i.1] = ((0 : Fin 2), (1 : ℤˣ)) := by
      convert hletter using 2
    rcases hs with rfl | rfl
    · have hss : strandSucc ((wheelBraidWord n)[i.1]).1 = (1 : Fin 3) := by
        rw [hle]; exact Fin.ext (by simp [val_strandSucc])
      have hnext := nextCrossing_wheelBraidWord_one (n := n) (j := 2 * k) (by omega)
      have hjl : 2 * k + 1 ≠ 2 * n := by omega
      rw [dite_eq_right hjl] at hnext
      have hnext' : (wheelBraidWord n).nextCrossing 1 i =
          ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := by
        convert hnext using 2; ext; exact hk
      have hin : (wheelBraidWord n).incomingSlot
          ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ 1 = 3 := by
        have hletter' := wheelBraidWord_getElem_odd (n := n) hkn
        have hp : (1 : Fin 3) = strand
            ((wheelBraidWord n)[2 * k + 1]'(by rw [length_wheelBraidWord]; omega)).1 := by
          rw [hletter']; exact Fin.ext (by simp [val_strand])
        rw [hp]
        exact (wheelBraidWord n).incomingSlot_strand _
      have hep : (wheelDiagram n).toPDCode.edgePair.val (crossingSlotEquiv _ (i, 1)) =
          crossingSlotEquiv _ (⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩, 3) := by
        change (wheelBraidWord n).closure.edgePair.val _ = _
        rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
        simp only [hss, hnext', hin]
      rw [hep, wheelFoxCokernelVal_crossingSlotEquiv, wheelFoxCokernelVal_crossingSlotEquiv]
      simp [wheelFoxCokernelSlotVal, heven, hdiv, (by omega : (2 * k + 1) % 2 = 1),
        (by omega : (2 * k + 1) / 2 = k)]
    · have hs0 : strand ((wheelBraidWord n)[i.1]).1 = (0 : Fin 3) := by
        rw [hle]; exact Fin.ext (by simp [val_strand])
      have hnext := nextCrossing_wheelBraidWord_zero (n := n) hkn
      have hnext' : (wheelBraidWord n).nextCrossing 0 i =
          ⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩ := by
        have h1 : (wheelBraidWord n).nextCrossing 0 i =
            (wheelBraidWord n).nextCrossing 0 ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := by
          congr 1; ext; exact hk
        rw [h1, hnext]
        split_ifs with hkl
        · ext; simp [hkl]
        · ext; simp [Nat.mod_eq_of_lt (by omega : k + 1 < n)]
      have hin : (wheelBraidWord n).incomingSlot
          ⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩ 0 = 3 := by
        have hletter' := wheelBraidWord_getElem_even (n := n) hkmod_lt
        have hp : (0 : Fin 3) = strand
            ((wheelBraidWord n)[2 * ((k + 1) % n)]'(by rw [length_wheelBraidWord]; omega)).1 := by
          rw [hletter']; exact Fin.ext (by simp [val_strand])
        rw [hp]
        exact (wheelBraidWord n).incomingSlot_strand _
      have hep : (wheelDiagram n).toPDCode.edgePair.val (crossingSlotEquiv _ (i, 2)) =
          crossingSlotEquiv _
            (⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩, 3) := by
        change (wheelBraidWord n).closure.edgePair.val _ = _
        rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
        simp only [hs0, hnext', hin]
      rw [hep, wheelFoxCokernelVal_crossingSlotEquiv, wheelFoxCokernelVal_crossingSlotEquiv]
      simpa [wheelFoxCokernelSlotVal, heven, hdiv,
        (by omega : (2 * ((k + 1) % n)) % 2 = 0),
        (by omega : (2 * ((k + 1) % n)) / 2 = (k + 1) % n)] using wheelCokernelX_mod hn k
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k + 1 := ⟨i.1 / 2, by omega⟩
    have hkn : k < n := by omega
    have hkmod_lt : (k + 1) % n < n := Nat.mod_lt (k + 1) (by omega)
    have hdiv : i.1 / 2 = k := by omega
    have hletter := wheelBraidWord_getElem_odd (n := n) hkn
    have hle : (wheelBraidWord n)[i.1] = ((1 : Fin 2), (-1 : ℤˣ)) := by
      convert hletter using 2
    rcases hs with rfl | rfl
    · have hss : strandSucc ((wheelBraidWord n)[i.1]).1 = (2 : Fin 3) := by
        rw [hle]; exact Fin.ext (by simp [val_strandSucc])
      have hnext := nextCrossing_wheelBraidWord_two (n := n) hkn
      have hnext' : (wheelBraidWord n).nextCrossing 2 i =
          ⟨2 * ((k + 1) % n) + 1, by rw [length_wheelBraidWord]; omega⟩ := by
        have h1 : (wheelBraidWord n).nextCrossing 2 i =
            (wheelBraidWord n).nextCrossing 2
              ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := by
          congr 1; ext; exact hk
        rw [h1, hnext]
        split_ifs with hkl
        · ext; simp [hkl]
        · ext; simp [Nat.mod_eq_of_lt (by omega : k + 1 < n)]
      have hin : (wheelBraidWord n).incomingSlot
          ⟨2 * ((k + 1) % n) + 1, by rw [length_wheelBraidWord]; omega⟩ 2 = 0 := by
        have hletter' := wheelBraidWord_getElem_odd (n := n) hkmod_lt
        have hp : (2 : Fin 3) = strandSucc
            ((wheelBraidWord n)[2 * ((k + 1) % n) + 1]'(by
              rw [length_wheelBraidWord]; omega)).1 := by
          rw [hletter']; exact Fin.ext (by simp [val_strandSucc])
        rw [hp]
        exact (wheelBraidWord n).incomingSlot_strandSucc _
      have hep : (wheelDiagram n).toPDCode.edgePair.val (crossingSlotEquiv _ (i, 1)) =
          crossingSlotEquiv _
            (⟨2 * ((k + 1) % n) + 1, by rw [length_wheelBraidWord]; omega⟩, 0) := by
        change (wheelBraidWord n).closure.edgePair.val _ = _
        rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
        simp only [hss, hnext', hin]
      rw [hep, wheelFoxCokernelVal_crossingSlotEquiv, wheelFoxCokernelVal_crossingSlotEquiv]
      simpa [wheelFoxCokernelSlotVal, hodd, one_ne_zero, hdiv,
        (by omega : (2 * ((k + 1) % n) + 1) % 2 = 1),
        (by omega : (2 * ((k + 1) % n) + 1) / 2 = (k + 1) % n)] using wheelCokernelZ_mod hn k
    · have hs1 : strand ((wheelBraidWord n)[i.1]).1 = (1 : Fin 3) := by
        rw [hle]; exact Fin.ext (by simp [val_strand])
      have hnext := nextCrossing_wheelBraidWord_one (n := n) (j := 2 * k + 1) (by omega)
      have hnext' : (wheelBraidWord n).nextCrossing 1 i =
          ⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩ := by
        have h1 : (wheelBraidWord n).nextCrossing 1 i =
            (wheelBraidWord n).nextCrossing 1
              ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := by
          congr 1; ext; exact hk
        rw [h1, hnext]
        split_ifs with hjl
        · have hk1 : k + 1 = n := by omega
          ext; simp [hk1]
        · have hk1 : k + 1 < n := by omega
          ext; simp [Nat.mod_eq_of_lt hk1]; omega
      have hin : (wheelBraidWord n).incomingSlot
          ⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩ 1 = 0 := by
        have hletter' := wheelBraidWord_getElem_even (n := n) hkmod_lt
        have hp : (1 : Fin 3) = strandSucc
            ((wheelBraidWord n)[2 * ((k + 1) % n)]'(by rw [length_wheelBraidWord]; omega)).1 := by
          rw [hletter']; exact Fin.ext (by simp [val_strandSucc])
        rw [hp]
        exact (wheelBraidWord n).incomingSlot_strandSucc _
      have hep : (wheelDiagram n).toPDCode.edgePair.val (crossingSlotEquiv _ (i, 2)) =
          crossingSlotEquiv _
            (⟨2 * ((k + 1) % n), by rw [length_wheelBraidWord]; omega⟩, 0) := by
        change (wheelBraidWord n).closure.edgePair.val _ = _
        rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
        simp only [hs1, hnext', hin]
      rw [hep, wheelFoxCokernelVal_crossingSlotEquiv, wheelFoxCokernelVal_crossingSlotEquiv]
      simp only [wheelFoxCokernelSlotVal, hodd, one_ne_zero, hdiv, ↓reduceIte,
        (by omega : (2 * ((k + 1) % n)) % 2 = 0),
        (by omega : (2 * ((k + 1) % n)) / 2 = (k + 1) % n)]
      exact wheelCokernelY_mod hn k

theorem wheelFoxCokernelVal_edgePair {n : ℕ} (hn : 1 ≤ n)
    (h : Fin (4 * (wheelBraidWord n).length)) :
    wheelFoxCokernelVal hn (.inl ((wheelDiagram n).toPDCode.edgePair.val h)) =
      wheelFoxCokernelVal hn (.inl h) := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
  fin_cases s
  · set h' := (wheelDiagram n).toPDCode.edgePair.val (crossingSlotEquiv _ (i, 0))
    have hinv : (wheelDiagram n).toPDCode.edgePair.val h' = crossingSlotEquiv _ (i, 0) :=
      PerfectMatching.apply_apply _ _
    obtain ⟨⟨i', s'⟩, hs'⟩ := (crossingSlotEquiv _).surjective h'
    have hor : (wheelDiagram n).orientation h' = true := by
      have h0 : (wheelDiagram n).orientation (crossingSlotEquiv _ (i, 0)) = false := by
        change (wheelBraidWord n).closure.orientation _ = false
        rw [BraidWord.orientation_closure]; decide
      have he := (wheelDiagram n).orientation_edgePair (crossingSlotEquiv _ (i, 0))
      rw [h0] at he
      simpa [h'] using he
    have hs'_out : s' = 1 ∨ s' = 2 := by
      rw [← hs'] at hor
      change (wheelBraidWord n).closure.orientation _ = true at hor
      rw [BraidWord.orientation_closure, decide_eq_true_iff] at hor
      exact hor
    change wheelFoxCokernelVal hn (.inl h') =
      wheelFoxCokernelVal hn (.inl (crossingSlotEquiv _ (i, 0)))
    rw [← hs', ← hinv, ← hs']
    exact (wheelFoxCokernelVal_edgePair_outgoing hn i' s' hs'_out).symm
  · exact wheelFoxCokernelVal_edgePair_outgoing hn i 1 (Or.inl rfl)
  · exact wheelFoxCokernelVal_edgePair_outgoing hn i 2 (Or.inr rfl)
  · set h' := (wheelDiagram n).toPDCode.edgePair.val (crossingSlotEquiv _ (i, 3))
    have hinv : (wheelDiagram n).toPDCode.edgePair.val h' = crossingSlotEquiv _ (i, 3) :=
      PerfectMatching.apply_apply _ _
    obtain ⟨⟨i', s'⟩, hs'⟩ := (crossingSlotEquiv _).surjective h'
    have hor : (wheelDiagram n).orientation h' = true := by
      have h3 : (wheelDiagram n).orientation (crossingSlotEquiv _ (i, 3)) = false := by
        change (wheelBraidWord n).closure.orientation _ = false
        rw [BraidWord.orientation_closure]; decide
      have he := (wheelDiagram n).orientation_edgePair (crossingSlotEquiv _ (i, 3))
      rw [h3] at he
      simpa [h'] using he
    have hs'_out : s' = 1 ∨ s' = 2 := by
      rw [← hs'] at hor
      change (wheelBraidWord n).closure.orientation _ = true at hor
      rw [BraidWord.orientation_closure, decide_eq_true_iff] at hor
      exact hor
    change wheelFoxCokernelVal hn (.inl h') =
      wheelFoxCokernelVal hn (.inl (crossingSlotEquiv _ (i, 3)))
    rw [← hs', ← hinv, ← hs']
    exact (wheelFoxCokernelVal_edgePair_outgoing hn i' s' hs'_out).symm

theorem wheelFoxCokernelVal_hover {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (wheelBraidWord n).length) (s : Fin 4)
    (hs : (wheelDiagram n).toPDCode.isOver i s = true) :
    wheelFoxCokernelVal hn (.inl ((wheelDiagram n).toPDCode.crossing i (s + 2))) =
      wheelFoxCokernelVal hn (.inl ((wheelDiagram n).toPDCode.crossing i s)) := by
  have hcr : ∀ t : Fin 4, (wheelDiagram n).toPDCode.crossing i t = crossingSlotEquiv _ (i, t) :=
    fun t ↦ by change (wheelBraidWord n).closure.crossing i t = _; rw [BraidWord.crossing_closure]
  rw [hcr, hcr, wheelFoxCokernelVal_crossingSlotEquiv, wheelFoxCokernelVal_crossingSlotEquiv]
  have hi2n : i.1 < 2 * n := length_wheelBraidWord n ▸ i.2
  have hparity : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
  rcases hparity with heven | hodd
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k := ⟨i.1 / 2, by omega⟩
    have hio : (wheelDiagram n).toPDCode.isOver i s = decide (s = 1 ∨ s = 3) := by
      have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
      rw [hi_eq, wheelDiagram_isOver_even (by omega : k < n)]
    rw [hio, decide_eq_true_iff] at hs
    rcases hs with rfl | rfl <;> simp [wheelFoxCokernelSlotVal, heven]
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k + 1 := ⟨i.1 / 2, by omega⟩
    have hio : (wheelDiagram n).toPDCode.isOver i s = decide (s = 0 ∨ s = 2) := by
      have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
      rw [hi_eq, wheelDiagram_isOver_odd (by omega : k < n)]
    rw [hio, decide_eq_true_iff] at hs
    rcases hs with rfl | rfl <;> simp [wheelFoxCokernelSlotVal, hodd]

theorem wheelFoxCokernelVal_hunder {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (wheelBraidWord n).length) (s : Fin 4)
    (hs : (wheelDiagram n).toPDCode.isOver i s = false) :
    (2 : ℤ) • wheelFoxCokernelVal hn (.inl ((wheelDiagram n).toPDCode.crossing i (s + 1))) -
      wheelFoxCokernelVal hn (.inl ((wheelDiagram n).toPDCode.crossing i s)) -
      wheelFoxCokernelVal hn (.inl ((wheelDiagram n).toPDCode.crossing i (s + 2))) = 0 := by
  have hcr : ∀ t : Fin 4, (wheelDiagram n).toPDCode.crossing i t = crossingSlotEquiv _ (i, t) :=
    fun t ↦ by change (wheelBraidWord n).closure.crossing i t = _; rw [BraidWord.crossing_closure]
  rw [hcr, hcr, hcr, wheelFoxCokernelVal_crossingSlotEquiv,
    wheelFoxCokernelVal_crossingSlotEquiv, wheelFoxCokernelVal_crossingSlotEquiv]
  have hi2n : i.1 < 2 * n := length_wheelBraidWord n ▸ i.2
  have hparity : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
  rcases hparity with heven | hodd
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k := ⟨i.1 / 2, by omega⟩
    have hio : (wheelDiagram n).toPDCode.isOver i s = decide (s = 1 ∨ s = 3) := by
      have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
      rw [hi_eq, wheelDiagram_isOver_even (by omega : k < n)]
    rw [hio, decide_eq_false_iff_not] at hs
    fin_cases s <;> simp_all [wheelFoxCokernelSlotVal]
  · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k + 1 := ⟨i.1 / 2, by omega⟩
    have hio : (wheelDiagram n).toPDCode.isOver i s = decide (s = 0 ∨ s = 2) := by
      have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
      rw [hi_eq, wheelDiagram_isOver_odd (by omega : k < n)]
    rw [hio, decide_eq_false_iff_not] at hs
    fin_cases s <;> simp_all [wheelFoxCokernelSlotVal]

/-- Linear map `ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) →ₗ[ℤ]
FoxMatrixCokernel n`. -/
def reducedFoxToCokernel {n : ℕ} (hn : 1 ≤ n) :
    ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) →ₗ[ℤ]
      FoxMatrixCokernel n :=
  (Submodule.span ℤ {foxColoringGenerator (wheelDiagram n).toPDCode (wheelBaseGen hn)}).liftQ
    (foxColoringLift (wheelDiagram n).toPDCode (wheelFoxCokernelVal hn)
      (wheelFoxCokernelVal_edgePair hn)
      (wheelFoxCokernelVal_hover hn)
      (wheelFoxCokernelVal_hunder hn))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      rw [LinearMap.mem_ker, foxColoringLift_foxColoringGenerator, wheelBaseGen_def,
        wheelFoxCokernelVal_crossingSlotEquiv]
      simp [wheelFoxCokernelSlotVal, wheelCokernelY]))

/-- Inverse linear map `FoxMatrixCokernel n →ₗ[ℤ]
ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn)`. -/
def cokernelToReducedFox {n : ℕ} (hn : 1 ≤ n) :
    FoxMatrixCokernel n →ₗ[ℤ]
      ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) :=
  let mkR :=
    (Submodule.span ℤ {foxColoringGenerator (wheelDiagram n).toPDCode (wheelBaseGen hn)}).mkQ
  let qX : Fin n → ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) :=
    fun k ↦ mkR (wheelArcX n k)
  let qY : Fin n → ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) :=
    fun k ↦ mkR (wheelArcY n k)
  let qZ : Fin n → ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) :=
    fun k ↦ mkR (wheelArcZ n k)
  have hy0 : qY ⟨0, hn⟩ = 0 := by
    dsimp only [qY, mkR]
    rw [wheelArcY_zero_eq_base hn, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span rfl
  have hunroll := wheel_unroll_of_y0_zero hn
    (fun m ↦ qX ⟨m % n, Nat.mod_lt m (by omega)⟩)
    (fun m ↦ qY ⟨m % n, Nat.mod_lt m (by omega)⟩)
    (fun m ↦ qZ ⟨m % n, Nat.mod_lt m (by omega)⟩)
    (by simpa [Nat.zero_mod] using hy0)
    (fun k hk ↦ by
      have hkmod : k % n = k := Nat.mod_eq_of_lt hk
      simp only [Nat.mod_mod, hkmod]
      dsimp only [qX, qY, mkR]
      rw [wheelArcX_succ_mod n ⟨k, hk⟩, map_sub, map_zsmul])
    (fun k hk ↦ by
      have hkmod : k % n = k := Nat.mod_eq_of_lt hk
      simp only [Nat.mod_mod, hkmod]
      dsimp only [qY, qZ, mkR]
      rw [wheelArcY_succ_mod n ⟨k, hk⟩])
    (fun k hk ↦ by
      have hkmod : k % n = k := Nat.mod_eq_of_lt hk
      simp only [Nat.mod_mod, hkmod]
      dsimp only [qZ, qX, mkR]
      rw [wheelArcZ_succ_mod n ⟨k, hk⟩, map_sub, map_zsmul])
    n
  have hrel0 : foxPx n • (-qX ⟨0, hn⟩) + foxPy n • qZ ⟨0, hn⟩ = 0 := by
    have hx := hunroll.1
    simp only [Nat.mod_self, Nat.zero_mod] at hx
    exact sub_eq_self.1 hx.symm
  have hrel1 : foxQx n • (-qX ⟨0, hn⟩) + foxQy n • qZ ⟨0, hn⟩ = 0 := by
    have hz := hunroll.2.1
    simp only [Nat.mod_self, Nat.zero_mod] at hz
    exact add_eq_left.1 hz.symm
  (foxRowSpace n).liftQ
    ({ toFun := fun v ↦ (-v 0) • qX ⟨0, hn⟩ + v 1 • qZ ⟨0, hn⟩
       map_add' := fun u v ↦ by
         simp only [Pi.add_apply, neg_add_rev, add_zsmul]
         abel
       map_smul' := fun r v ↦ by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, zsmul_add, mul_zsmul,
           neg_zsmul, smul_neg] } :
      (Fin 2 → ℤ) →ₗ[ℤ]
        ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      fin_cases i
      · have hr0 : foxMatrix n 0 0 = foxPx n ∧ foxMatrix n 0 1 = foxPy n := by
          simp [← foxRelationMatrix_eq_foxMatrix]
        simpa [hr0] using hrel0
      · have hr1 : foxMatrix n 1 0 = foxQx n ∧ foxMatrix n 1 1 = foxQy n := by
          simp [← foxRelationMatrix_eq_foxMatrix]
        simpa [hr1] using hrel1))

/-- Explicit `ℤ`-linear isomorphism between `ReducedFoxColoringGroup (wheelDiagram n).toPDCode`
and the row-relation cokernel of `foxMatrix n` (Lemma 2.7, `1 ≤ n`). -/
def reducedFoxColoringGroupWheelEquivCokernel {n : ℕ} (hn : 1 ≤ n) :
    ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) ≃ₗ[ℤ]
      FoxMatrixCokernel n :=
  LinearEquiv.ofLinearMap (reducedFoxToCokernel hn) (cokernelToReducedFox hn)
    (by
      apply LinearMap.ext fun q ↦ ?_
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have hleft : (-v 0) • foxCokernelMk n ![-1, 0] + v 1 • foxCokernelMk n ![0, 1] =
            foxCokernelMk n v := by
          rw [← map_zsmul, ← map_zsmul, ← map_add]
          congr 1
          ext i
          fin_cases i <;> simp
        simp only [LinearMap.comp_apply, LinearMap.id_apply, cokernelToReducedFox,
          reducedFoxToCokernel, Submodule.mkQ_apply, Submodule.liftQ_apply,
          LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zsmul,
          foxColoringLift_foxColoringGenerator, wheelArcX_def, wheelArcZ_def]
        rw [wheelFoxCokernelVal_crossingSlotEquiv, wheelFoxCokernelVal_crossingSlotEquiv]
        simpa [wheelFoxCokernelSlotVal, wheelCokernelX, wheelCokernelZ, foxCokernelMk] using hleft)
    (by
      apply LinearMap.ext fun q ↦ ?_
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        change cokernelToReducedFox hn (reducedFoxToCokernel hn (Submodule.Quotient.mk x)) =
          Submodule.Quotient.mk x
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        have hf : f = ∑ g : FoxGen (wheelDiagram n).toPDCode, f g • Pi.single g (1 : ℤ) := by
          ext g; simp [Finset.sum_apply, Pi.single_apply]
        have hx : (Submodule.Quotient.mk f : FoxColoringGroup (wheelDiagram n).toPDCode) =
            ∑ g : FoxGen (wheelDiagram n).toPDCode,
              f g • foxColoringGenerator (wheelDiagram n).toPDCode g := by
          conv_lhs => rw [hf]
          change (Submodule.span ℤ (Set.range (foxRelation (wheelDiagram n).toPDCode))).mkQ
            (∑ g, f g • Pi.single g (1 : ℤ)) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [map_smul]; rfl
        rw [hx]
        change cokernelToReducedFox hn (reducedFoxToCokernel hn
          ((Submodule.span ℤ
            {foxColoringGenerator (wheelDiagram n).toPDCode (wheelBaseGen hn)}).mkQ
              (∑ g, f g • foxColoringGenerator (wheelDiagram n).toPDCode g))) =
          (Submodule.span ℤ
            {foxColoringGenerator (wheelDiagram n).toPDCode (wheelBaseGen hn)}).mkQ
              (∑ g, f g • foxColoringGenerator (wheelDiagram n).toPDCode g)
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [map_zsmul, map_zsmul, map_zsmul]
        congr 1
        rw [Submodule.mkQ_apply]
        simp only [reducedFoxToCokernel, Submodule.liftQ_apply,
          foxColoringLift_foxColoringGenerator]
        rcases g with h | c
        · obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv _).surjective h
          rw [wheelFoxCokernelVal_crossingSlotEquiv]
          let mkR := (Submodule.span ℤ
            {foxColoringGenerator (wheelDiagram n).toPDCode (wheelBaseGen hn)}).mkQ
          let qX : Fin n → ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) :=
            fun k ↦ mkR (wheelArcX n k)
          let qY : Fin n → ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) :=
            fun k ↦ mkR (wheelArcY n k)
          let qZ : Fin n → ReducedFoxColoringGroup (wheelDiagram n).toPDCode (wheelBaseGen hn) :=
            fun k ↦ mkR (wheelArcZ n k)
          have hy0 : qY ⟨0, hn⟩ = 0 := by
            dsimp only [qY, mkR]
            rw [wheelArcY_zero_eq_base hn, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Submodule.subset_span rfl
          have hunroll := wheel_unroll_of_y0_zero hn
            (fun m ↦ qX ⟨m % n, Nat.mod_lt m (by omega)⟩)
            (fun m ↦ qY ⟨m % n, Nat.mod_lt m (by omega)⟩)
            (fun m ↦ qZ ⟨m % n, Nat.mod_lt m (by omega)⟩)
            (by simpa [Nat.zero_mod] using hy0)
            (fun k hk ↦ by
              have hkmod : k % n = k := Nat.mod_eq_of_lt hk
              simp only [Nat.mod_mod, hkmod]; dsimp only [qX, qY, mkR]
              rw [wheelArcX_succ_mod n ⟨k, hk⟩, map_sub, map_zsmul])
            (fun k hk ↦ by
              have hkmod : k % n = k := Nat.mod_eq_of_lt hk
              simp only [Nat.mod_mod, hkmod]; dsimp only [qY, qZ, mkR]
              rw [wheelArcY_succ_mod n ⟨k, hk⟩])
            (fun k hk ↦ by
              have hkmod : k % n = k := Nat.mod_eq_of_lt hk
              simp only [Nat.mod_mod, hkmod]; dsimp only [qZ, qX, mkR]
              rw [wheelArcZ_succ_mod n ⟨k, hk⟩, map_sub, map_zsmul])
          have hliftX : ∀ m, cokernelToReducedFox hn (wheelCokernelX n m) =
              qX ⟨m % n, Nat.mod_lt m (by omega)⟩ := fun m ↦ by
            have h1 := (hunroll m).1
            simp only [Nat.zero_mod, Nat.mod_mod] at h1
            rw [h1]
            simp only [cokernelToReducedFox, wheelCokernelX, foxCokernelMk, Submodule.mkQ_apply,
              map_sub, map_add, map_neg, map_zsmul, Submodule.liftQ_apply, LinearMap.coe_mk,
              AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg,
              one_zsmul, neg_zero, zero_zsmul, add_zero, zero_add]
            rfl
          have hliftZ : ∀ m, cokernelToReducedFox hn (wheelCokernelZ n m) =
              qZ ⟨m % n, Nat.mod_lt m (by omega)⟩ := fun m ↦ by
            have h2 := (hunroll m).2.1
            simp only [Nat.zero_mod, Nat.mod_mod] at h2
            rw [h2]
            simp only [cokernelToReducedFox, wheelCokernelZ, foxCokernelMk, Submodule.mkQ_apply,
              map_add, map_neg, map_zsmul, Submodule.liftQ_apply, LinearMap.coe_mk,
              AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg,
              one_zsmul, neg_zero, zero_zsmul, add_zero, zero_add]
            rfl
          have hliftY : ∀ m, cokernelToReducedFox hn (wheelCokernelY n m) =
              qY ⟨m % n, Nat.mod_lt m (by omega)⟩ := fun m ↦ by
            cases m with
            | zero =>
              simp [wheelCokernelY, hy0]
            | succ r =>
              simp only [wheelCokernelY, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hliftZ]
              have h3 := (hunroll (r + 1)).2.2 r rfl
              have h2 := (hunroll r).2.1
              simp only [Nat.zero_mod, Nat.mod_mod] at h2 h3
              rw [h3, h2]
          have hi2n : i.1 < 2 * n := length_wheelBraidWord n ▸ i.2
          have hparity : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
          rcases hparity with heven | hodd
          · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k := ⟨i.1 / 2, by omega⟩
            have hkn : k < n := by omega
            have hkfin : (⟨k % n, Nat.mod_lt k (by omega)⟩ : Fin n) = ⟨k, hkn⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hkn)
            have hdiv : i.1 / 2 = k := by omega
            fin_cases s
            · simp only [wheelFoxCokernelSlotVal, heven, hdiv, ↓reduceIte]
              change cokernelToReducedFox hn (wheelCokernelY n k) = _
              rw [hliftY, hkfin]
              have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq]; rfl
            · simp only [wheelFoxCokernelSlotVal, heven, hdiv, ↓reduceIte]
              change cokernelToReducedFox hn (wheelCokernelX n k) = _
              rw [hliftX, hkfin]
              dsimp only [qX, mkR]
              have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq, ← wheel_slot_even_one]; rfl
            · simp only [wheelFoxCokernelSlotVal, heven, hdiv, ↓reduceIte]
              change cokernelToReducedFox hn ((2 : ℤ) • wheelCokernelX n k - wheelCokernelY n k) = _
              rw [map_sub, map_zsmul, hliftX, hliftY, hkfin]
              dsimp only [qX, qY, mkR]
              rw [← map_zsmul, ← map_sub]
              have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq, ← wheel_slot_even_two]; rfl
            · simp only [wheelFoxCokernelSlotVal, heven, hdiv, ↓reduceIte]
              change cokernelToReducedFox hn (wheelCokernelX n k) = _
              rw [hliftX, hkfin]
              have hi_eq : i = ⟨2 * k, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq]; rfl
          · obtain ⟨k, hk⟩ : ∃ k, i.1 = 2 * k + 1 := ⟨i.1 / 2, by omega⟩
            have hkn : k < n := by omega
            have hkfin : (⟨k % n, Nat.mod_lt k (by omega)⟩ : Fin n) = ⟨k, hkn⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hkn)
            have hdiv : i.1 / 2 = k := by omega
            fin_cases s
            · simp only [wheelFoxCokernelSlotVal, hodd, one_ne_zero, hdiv, ↓reduceIte]
              change cokernelToReducedFox hn (wheelCokernelZ n k) = _
              rw [hliftZ, hkfin]
              have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq]; rfl
            · simp only [wheelFoxCokernelSlotVal, hodd, one_ne_zero, hdiv, ↓reduceIte]
              change cokernelToReducedFox hn ((2 : ℤ) • wheelCokernelZ n k - wheelCokernelX n k) = _
              rw [map_sub, map_zsmul, hliftZ, hliftX, hkfin]
              dsimp only [qZ, qX, mkR]
              rw [← map_zsmul, ← map_sub]
              have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq, ← wheel_slot_odd_one]; rfl
            · simp only [wheelFoxCokernelSlotVal, hodd, one_ne_zero, hdiv, ↓reduceIte]
              change cokernelToReducedFox hn (wheelCokernelZ n k) = _
              rw [hliftZ, hkfin]
              dsimp only [qZ, mkR]
              have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq, ← wheel_slot_odd_two]; rfl
            · simp only [wheelFoxCokernelSlotVal, hodd, one_ne_zero, hdiv, ↓reduceIte]
              change cokernelToReducedFox hn (wheelCokernelX n k) = _
              rw [hliftX, hkfin]
              dsimp only [qX, mkR]
              have hi_eq : i = ⟨2 * k + 1, by rw [length_wheelBraidWord]; omega⟩ := Fin.ext hk
              rw [hi_eq, ← wheel_slot_odd_three]; rfl
        · have hc : c.1 < 0 := crossinglessComponentCount_wheelDiagram hn ▸ c.isLt
          exact absurd hc (by omega))

end Papers.arxiv_2310_19979
