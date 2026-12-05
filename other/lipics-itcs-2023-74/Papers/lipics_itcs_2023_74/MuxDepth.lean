module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Balagopal Komarath, and
   Nitin Saurabh, "Karchmer-Wigderson Games for Hazard-Free Computation", lipics-itcs-2023-74,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.74. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_74.MuxSize
import Mathlib.Tactic.Linarith

/-!
# Depth-`2n + 1` Hazard-Free Formulas for `MUX_n` (Section 5.4)

This module formalizes Section 5.4 of the paper:
* **Proposition 26**: Any protocol solving the extended game `e-KW_{MUX_n}^u` (with an extra
  all-dummy row) reduces to a protocol for `KW_{MUX_n}^u` with no larger depth or leaf count.
* **Lemma 27**: Recursive protocol for `e-KW_{MUX_n}^u` achieving communication depth `2n + 1`.
* **Theorem 25**: For all `n ≥ 1`, `MUX_n` has a hazard-free De Morgan formula of depth at most
  `2n + 1` and leaf size at most `2.25 * 3 ^ n - n / 2 - 1.25` (equivalently
  `4 * size ≤ 9 * 3 ^ n - 2 * n - 5`).
-/

public section

namespace Papers.lipics_itcs_2023_74

open Cslib Cslib.Circuits Cslib.Communication

/-! ### Extended Hazard-Free KW Game `e-KW_{MUX_n}^u` and Proposition 26 -/

/-- Valid-output relation for the extended hazard-free Karchmer-Wigderson game `e-KW_{MUX_n}^u`:
Alice receives `α? : Option (TernaryString n)` (where `none` is the auxiliary dummy row), Bob
receives `β : TernaryString n`, and valid outputs are `none` (the dummy symbol `0`) on the dummy
row or `some k` satisfying `muxKWRel n α β k` on prime-implicant rows `some α`. -/
@[expose] public def extMuxRel (n : ℕ) :
    Option (TernaryString n) → TernaryString n → Option (Fin (n + 2 ^ n)) → Prop
  | none, _, none => True
  | none, _, some _ => False
  | some _, _, none => False
  | some α, β, some k => muxKWRel n α β k

private def mapOptProtocol {X Y Z W : Type*} (g : Z → W) :
    Protocol X Y Z → Protocol X Y W
  | .output z => .output (g z)
  | .alice s k₀ k₁ => .alice s (mapOptProtocol g k₀) (mapOptProtocol g k₁)
  | .bob s k₀ k₁ => .bob s (mapOptProtocol g k₀) (mapOptProtocol g k₁)

private theorem run_mapOptProtocol {X Y Z W : Type*} (g : Z → W)
    (p : Protocol X Y Z) (x : X) (y : Y) :
    (mapOptProtocol g p).run x y = g (p.run x y) := by
  induction p with
  | output _ => rfl
  | alice s _ _ ih₀ ih₁ =>
    simp only [mapOptProtocol, Protocol.run]
    cases s x <;> simp [ih₀, ih₁]
  | bob s _ _ ih₀ ih₁ =>
    simp only [mapOptProtocol, Protocol.run]
    cases s y <;> simp [ih₀, ih₁]

@[simp] private theorem depth_mapOptProtocol {X Y Z W : Type*} (g : Z → W)
    (p : Protocol X Y Z) :
    (mapOptProtocol g p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    simp [mapOptProtocol, Protocol.depth, ih₀, ih₁]

@[simp] private theorem leafCount_mapOptProtocol {X Y Z W : Type*} (g : Z → W)
    (p : Protocol X Y Z) :
    (mapOptProtocol g p).leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    simp [mapOptProtocol, Protocol.leafCount, ih₀, ih₁]

/-- **Proposition 26**: Any protocol solving `e-KW_{MUX_n}^u` yields a protocol solving
`KW_{MUX_n}^u` on prime implicants and prime implicates with no larger depth or leaf count, and
hence yields a hazard-free De Morgan formula for `MUX_n` of the same depth and leaf count. -/
public theorem prop26_ext_reduces_to_mux (n : ℕ)
    (p : Protocol (Option (TernaryString n)) (TernaryString n) (Option (Fin (n + 2 ^ n))))
    (hp : p.Solves (extMuxRel n) Set.univ Set.univ) :
    ∃ q : HFKWProtocol (n + 2 ^ n),
      q.Solves DiffersStableAt
        {γ | IsPrimeImplicant (mux n) γ} {δ | IsPrimeImplicate (mux n) δ} ∧
      q.depth ≤ p.depth ∧ q.leafCount ≤ p.leafCount := by
  have hne : NeZero (n + 2 ^ n) := ⟨by have := Nat.one_le_pow n 2 (by decide); omega⟩
  let q : HFKWProtocol (n + 2 ^ n) :=
    (mapOptProtocol (·.getD 0) p).comap (fun γ => some (selPart γ)) selPart
  refine ⟨q, fun γ hγ δ hδ => ?_, by simp [q], by simp [q, Protocol.leafCount_comap]⟩
  have hrel := hp (some (selPart γ)) trivial (selPart δ) trivial
  rw [Protocol.run_comap, run_mapOptProtocol]
  cases hrun : p.run (some (selPart γ)) (selPart δ) with
  | none =>
    rw [hrun] at hrel
    cases hrel
  | some k =>
    rw [hrun] at hrel
    simp only [Option.getD_some]
    obtain ⟨σ, hσ⟩ := (prop14_isPrimeImplicant_mux_iff γ).mp hγ
    obtain ⟨τ, hτ⟩ := (prop14_isPrimeImplicate_mux_iff δ).mp hδ
    have hs1 : selPart γ = σ := by rw [hσ, selPart_muxPrimeImp]
    have hs2 : selPart δ = τ := by rw [hτ, selPart_muxPrimeImp0]
    rw [hs1, hs2] at hrel
    rw [hσ, hτ]
    exact hrel

/-! ### Mutual Recursive Protocols for `KW_{MUX_n}^u` and `e-KW_{MUX_n}^u` -/

@[inline] private def isSomeTrue : Option Bool → Bool
  | some true => true
  | _ => false

@[inline] private def isSomeFalse : Option Bool → Bool
  | some false => true
  | _ => false

private def baseMuxProtocol1 :
    Protocol (TernaryString 1) (TernaryString 1) (Fin (1 + 2 ^ 1)) :=
  .alice (fun α => isSomeTrue (α 0))
    (.bob (fun β => isSomeTrue (β 0))
      (.output (dataIdx 1 ⟨0, by decide⟩))
      (.alice (fun α => isSomeFalse (α 0))
        (.output (dataIdx 1 ⟨1, by decide⟩))
        (.output (selIdx 1 0))))
    (.bob (fun β => isSomeFalse (β 0))
      (.output (dataIdx 1 ⟨1, by decide⟩))
      (.output (selIdx 1 0)))

private def baseExtMuxProtocol1 :
    Protocol (Option (TernaryString 1)) (TernaryString 1) (Option (Fin (1 + 2 ^ 1))) :=
  .alice (fun α? => match α? with | none => true | some α => isSomeTrue (α 0))
    (.bob (fun β => isSomeTrue (β 0))
      (.output (some (dataIdx 1 ⟨0, by decide⟩)))
      (.alice (fun α? => match α? with | none => false | some α => isSomeFalse (α 0))
        (.output (some (dataIdx 1 ⟨1, by decide⟩)))
        (.output (some (selIdx 1 0)))))
    (.bob (fun β => isSomeFalse (β 0))
      (.alice (Option.isNone)
        (.output (some (dataIdx 1 ⟨1, by decide⟩)))
        (.output none))
      (.alice (Option.isNone)
        (.output (some (selIdx 1 0)))
        (.output none)))

/-- Recursive construction of the depth-`(2n + 1)` pair `(Π_n, e-Π_n)` solving `KW_{MUX_n}^u`
(restricted to prime implicants/implicates) and `e-KW_{MUX_n}^u`, indexed by `m = n - 1`. -/
private def muxAndExtProtoAux :
    (m : ℕ) →
      Protocol (TernaryString (m + 1)) (TernaryString (m + 1)) (Fin ((m + 1) + 2 ^ (m + 1))) ×
      Protocol (Option (TernaryString (m + 1))) (TernaryString (m + 1))
        (Option (Fin ((m + 1) + 2 ^ (m + 1))))
  | 0 => (baseMuxProtocol1, baseExtMuxProtocol1)
  | m + 1 =>
    let pm := (muxAndExtProtoAux m).1
    let pe := (muxAndExtProtoAux m).2
    let pMain :=
      .alice (fun α : TernaryString (m + 2) => isSomeTrue (α 0))
        (.bob (fun β : TernaryString (m + 2) => isSomeTrue (β 0))
          (mapOptProtocol (leftMuxIdx (m + 1)) (pm.comap Fin.tail Fin.tail))
          (mapOptProtocol
            (fun o => match o with
              | none => selIdx (m + 2) 0
              | some k => rightMuxIdx (m + 1) k)
            (pe.comap
              (fun α => if isSomeFalse (α 0) then none else some (Fin.tail α))
              Fin.tail)))
        (.bob (fun β : TernaryString (m + 2) => isSomeFalse (β 0))
          (mapOptProtocol (rightMuxIdx (m + 1)) (pm.comap Fin.tail Fin.tail))
          (.output (selIdx (m + 2) 0)))
    let pExt :=
      .alice (fun α? : Option (TernaryString (m + 2)) =>
          match α? with | none => true | some α => isSomeTrue (α 0))
        (.bob (fun β : TernaryString (m + 2) => isSomeTrue (β 0))
          (mapOptProtocol (fun k => some (leftMuxIdx (m + 1) k))
            (pm.comap
              (fun α? => match α? with | none => (fun _ => none) | some α => Fin.tail α)
              Fin.tail))
          (mapOptProtocol
            (fun o => match o with
              | none => some (selIdx (m + 2) 0)
              | some k => some (rightMuxIdx (m + 1) k))
            (pe.comap
              (fun α? => match α? with
                | none => none
                | some α => if isSomeFalse (α 0) then none else some (Fin.tail α))
              Fin.tail)))
        (.bob (fun β : TernaryString (m + 2) => isSomeFalse (β 0))
          (mapOptProtocol (Option.map (rightMuxIdx (m + 1)))
            (pe.comap (Option.map Fin.tail) Fin.tail))
          (.alice Option.isNone
            (.output (some (selIdx (m + 2) 0)))
            (.output none)))
    (pMain, pExt)

private theorem muxProtoAux_base_correct (α β : TernaryString 1) :
    muxKWRel 1 α β (baseMuxProtocol1.run α β) := by
  have hp := prop15_mux_kw_one (α 0) (β 0)
  have hαeq : (fun _ : Fin 1 => α 0) = α := funext fun i => by rw [Subsingleton.elim i 0]
  have hβeq : (fun _ : Fin 1 => β 0) = β := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hαeq, hβeq] at hp
  simp only [baseMuxProtocol1, Protocol.run]
  rcases hα : α 0 with _ | (_ | _) <;> rcases hβ : β 0 with _ | (_ | _) <;>
    simp only [hα, hβ, isSomeTrue, isSomeFalse, Bool.cond_true, Bool.cond_false] at hp ⊢
  · exact hp.2.1.mpr ⟨bitInstabLe_none _, bitInstabLe_none _⟩
  · exact hp.2.1.mpr ⟨bitInstabLe_none _, bitInstabLe_refl _⟩
  · exact hp.2.2.mpr ⟨bitInstabLe_none _, bitInstabLe_refl _⟩
  · exact hp.2.1.mpr ⟨bitInstabLe_refl _, bitInstabLe_none _⟩
  · exact hp.2.1.mpr ⟨bitInstabLe_refl _, bitInstabLe_refl _⟩
  · exact hp.1.mpr (by simp)
  · exact hp.2.2.mpr ⟨bitInstabLe_refl _, bitInstabLe_none _⟩
  · exact hp.1.mpr (by simp)
  · exact hp.2.2.mpr ⟨bitInstabLe_refl _, bitInstabLe_refl _⟩

private theorem extMuxProtoAux_base_correct (α? : Option (TernaryString 1)) (β : TernaryString 1) :
    extMuxRel 1 α? β (baseExtMuxProtocol1.run α? β) := by
  rcases α? with _ | α
  · simp only [baseExtMuxProtocol1, Protocol.run]
    rcases hβ : β 0 with _ | (_ | _) <;>
      simp [isSomeTrue, isSomeFalse, extMuxRel]
  · have hp := prop15_mux_kw_one (α 0) (β 0)
    have hαeq : (fun _ : Fin 1 => α 0) = α := funext fun i => by rw [Subsingleton.elim i 0]
    have hβeq : (fun _ : Fin 1 => β 0) = β := funext fun i => by rw [Subsingleton.elim i 0]
    rw [hαeq, hβeq] at hp
    simp only [baseExtMuxProtocol1, Protocol.run]
    rcases hα : α 0 with _ | (_ | _) <;> rcases hβ : β 0 with _ | (_ | _) <;>
      simp only [hα, hβ, isSomeTrue, isSomeFalse, Option.isNone_some,
        Bool.cond_true, Bool.cond_false, extMuxRel] at hp ⊢
    · exact hp.2.1.mpr ⟨bitInstabLe_none _, bitInstabLe_none _⟩
    · exact hp.2.1.mpr ⟨bitInstabLe_none _, bitInstabLe_refl _⟩
    · exact hp.2.2.mpr ⟨bitInstabLe_none _, bitInstabLe_refl _⟩
    · exact hp.2.1.mpr ⟨bitInstabLe_refl _, bitInstabLe_none _⟩
    · exact hp.2.1.mpr ⟨bitInstabLe_refl _, bitInstabLe_refl _⟩
    · exact hp.1.mpr (by simp)
    · exact hp.2.2.mpr ⟨bitInstabLe_refl _, bitInstabLe_none _⟩
    · exact hp.1.mpr (by simp)
    · exact hp.2.2.mpr ⟨bitInstabLe_refl _, bitInstabLe_refl _⟩

private theorem muxProto_extMuxProto_correct :
    ∀ m : ℕ,
      (∀ α β : TernaryString (m + 1),
        muxKWRel (m + 1) α β ((muxAndExtProtoAux m).1.run α β)) ∧
      (∀ α? : Option (TernaryString (m + 1)), ∀ β : TernaryString (m + 1),
        extMuxRel (m + 1) α? β ((muxAndExtProtoAux m).2.run α? β))
  | 0 => ⟨muxProtoAux_base_correct, extMuxProtoAux_base_correct⟩
  | m + 1 => by
    obtain ⟨ihM, ihE⟩ := muxProto_extMuxProto_correct m
    constructor
    · intro α β
      rw [← Fin.cons_self_tail α, ← Fin.cons_self_tail β]
      generalize α 0 = a
      generalize β 0 = b
      set α' := Fin.tail α
      set β' := Fin.tail β
      rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
        simp only [muxAndExtProtoAux, Protocol.run, run_mapOptProtocol, Protocol.run_comap,
          Fin.cons_zero, Fin.tail_cons, isSomeTrue, isSomeFalse,
          Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      · exact prop15_left_block (bitInstabLe_none _) (bitInstabLe_none _) α' β' _ (ihM α' β')
      · exact prop15_left_block (bitInstabLe_none _) (bitInstabLe_refl _) α' β' _ (ihM α' β')
      · have hE := ihE (some α') β'
        cases hrun : (muxAndExtProtoAux m).2.run (some α') β' with
        | none => rw [hrun] at hE; cases hE
        | some k =>
          rw [hrun] at hE
          exact prop15_right_block (bitInstabLe_none _) (bitInstabLe_refl _) α' β' k hE
      · exact prop15_left_block (bitInstabLe_refl _) (bitInstabLe_none _) α' β' _ (ihM α' β')
      · exact prop15_left_block (bitInstabLe_refl _) (bitInstabLe_refl _) α' β' _ (ihM α' β')
      · have hE := ihE none β'
        cases hrun : (muxAndExtProtoAux m).2.run none β' with
        | none =>
          exact prop15_selector_block (by simp) (by simp) (by simp) α' β'
        | some k => rw [hrun] at hE; cases hE
      · exact prop15_right_block (bitInstabLe_refl _) (bitInstabLe_none _) α' β' _ (ihM α' β')
      · exact prop15_selector_block (by simp) (by simp) (by simp) α' β'
      · exact prop15_right_block (bitInstabLe_refl _) (bitInstabLe_refl _) α' β' _ (ihM α' β')
    · intro α? β
      rcases α? with _ | α
      · rw [← Fin.cons_self_tail β]
        generalize β 0 = b
        set β' := Fin.tail β
        rcases b with _ | (_ | _) <;>
          simp only [muxAndExtProtoAux, Protocol.run, run_mapOptProtocol, Protocol.run_comap,
            Fin.cons_zero, Fin.tail_cons, Option.isNone_none, Option.map_none,
            isSomeTrue, isSomeFalse, Bool.cond_true, Bool.cond_false, extMuxRel]
        · have hE := ihE none β'
          cases hrun : (muxAndExtProtoAux m).2.run none β' with
          | none => simp
          | some k => rw [hrun] at hE; cases hE
        · have hE := ihE none β'
          cases hrun : (muxAndExtProtoAux m).2.run none β' with
          | none => simp
          | some k => rw [hrun] at hE; cases hE
      · rw [← Fin.cons_self_tail α, ← Fin.cons_self_tail β]
        generalize α 0 = a
        generalize β 0 = b
        set α' := Fin.tail α
        set β' := Fin.tail β
        rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
          simp only [muxAndExtProtoAux, Protocol.run, run_mapOptProtocol, Protocol.run_comap,
            Fin.cons_zero, Fin.tail_cons, Option.isNone_some, Option.map_some,
            isSomeTrue, isSomeFalse, Bool.cond_true, Bool.cond_false,
            Bool.false_eq_true, ↓reduceIte, extMuxRel]
        · exact prop15_left_block (bitInstabLe_none _) (bitInstabLe_none _) α' β' _ (ihM α' β')
        · exact prop15_left_block (bitInstabLe_none _) (bitInstabLe_refl _) α' β' _ (ihM α' β')
        · have hE := ihE (some α') β'
          cases hrun : (muxAndExtProtoAux m).2.run (some α') β' with
          | none => rw [hrun] at hE; cases hE
          | some k =>
            rw [hrun] at hE
            exact prop15_right_block (bitInstabLe_none _) (bitInstabLe_refl _) α' β' k hE
        · exact prop15_left_block (bitInstabLe_refl _) (bitInstabLe_none _) α' β' _ (ihM α' β')
        · exact prop15_left_block (bitInstabLe_refl _) (bitInstabLe_refl _) α' β' _ (ihM α' β')
        · have hE := ihE none β'
          cases hrun : (muxAndExtProtoAux m).2.run none β' with
          | none => exact prop15_selector_block (by simp) (by simp) (by simp) α' β'
          | some k => rw [hrun] at hE; cases hE
        · have hE := ihE (some α') β'
          cases hrun : (muxAndExtProtoAux m).2.run (some α') β' with
          | none => rw [hrun] at hE; cases hE
          | some k =>
            rw [hrun] at hE
            simp only [Option.map_some]
            exact prop15_right_block (bitInstabLe_refl _) (bitInstabLe_none _) α' β' k hE
        · exact prop15_selector_block (by simp) (by simp) (by simp) α' β'
        · have hE := ihE (some α') β'
          cases hrun : (muxAndExtProtoAux m).2.run (some α') β' with
          | none => rw [hrun] at hE; cases hE
          | some k =>
            rw [hrun] at hE
            simp only [Option.map_some]
            exact prop15_right_block (bitInstabLe_refl _) (bitInstabLe_refl _) α' β' k hE

private theorem muxProto_extMuxProto_depth :
    ∀ m : ℕ,
      (muxAndExtProtoAux m).1.depth ≤ 2 * (m + 1) + 1 ∧
      (muxAndExtProtoAux m).2.depth ≤ 2 * (m + 1) + 1
  | 0 => by
    simp [muxAndExtProtoAux, baseMuxProtocol1, baseExtMuxProtocol1, Protocol.depth]
  | m + 1 => by
    obtain ⟨ihM, ihE⟩ := muxProto_extMuxProto_depth m
    constructor
    · simp only [muxAndExtProtoAux, Protocol.depth, depth_mapOptProtocol, Protocol.depth_comap]
      omega
    · simp only [muxAndExtProtoAux, Protocol.depth, depth_mapOptProtocol, Protocol.depth_comap]
      omega

private def seqST : ℕ → ℕ × ℕ
  | 0 => (5, 7)
  | m + 1 =>
    let st := seqST m
    (2 * st.1 + st.2 + 1, st.1 + 2 * st.2 + 2)

private theorem muxProtoAux_leafCount :
    ∀ m : ℕ,
      (muxAndExtProtoAux m).1.leafCount = (seqST m).1 ∧
      (muxAndExtProtoAux m).2.leafCount = (seqST m).2
  | 0 => by
    simp [muxAndExtProtoAux, baseMuxProtocol1, baseExtMuxProtocol1, Protocol.leafCount, seqST]
  | m + 1 => by
    obtain ⟨ihM, ihE⟩ := muxProtoAux_leafCount m
    constructor
    · simp only [muxAndExtProtoAux, Protocol.leafCount, leafCount_mapOptProtocol,
        Protocol.leafCount_comap, ihM, ihE, seqST]
      omega
    · simp only [muxAndExtProtoAux, Protocol.leafCount, leafCount_mapOptProtocol,
        Protocol.leafCount_comap, ihM, ihE, seqST]
      omega

private theorem seqS_closed_form (m : ℕ) :
    4 * (seqST m).1 = 9 * 3 ^ (m + 1) - 2 * (m + 1) - 5 := by
  have haux : ∀ k : ℕ,
      2 * ((seqST k).1 + (seqST k).2) = 9 * 3 ^ (k + 1) - 3 ∧
      (seqST k).2 = (seqST k).1 + (k + 2) := by
    intro k
    induction k with
    | zero =>
      simp [seqST]
    | succ k ih =>
      obtain ⟨hsum, hdiff⟩ := ih
      have hS : (seqST (k + 1)).1 = 2 * (seqST k).1 + (seqST k).2 + 1 := rfl
      have hT : (seqST (k + 1)).2 = (seqST k).1 + 2 * (seqST k).2 + 2 := rfl
      constructor
      · have hpow : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by decide)
        rw [pow_succ']
        omega
      · omega
  obtain ⟨hsum, hdiff⟩ := haux m
  have hpow : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow (m + 1) 3 (by decide)
  omega

/-- **Lemma 27**: For all `n ≥ 1`, there exists a protocol solving the extended game
`e-KW_{MUX_n}^u` with communication depth at most `2 * n + 1`. -/
public theorem lemma27_extMuxProtocol_depth (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : Protocol (Option (TernaryString n)) (TernaryString n) (Option (Fin (n + 2 ^ n))),
      p.Solves (extMuxRel n) Set.univ Set.univ ∧ p.depth ≤ 2 * n + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨(muxAndExtProtoAux m).2, fun α? _ β _ => (muxProto_extMuxProto_correct m).2 α? β,
    (muxProto_extMuxProto_depth m).2⟩

/-- **Theorem 25**: For all `n ≥ 1`, `MUX_n` has a hazard-free De Morgan formula of depth at most
`2 * n + 1` and leaf size at most `2.25 * 3 ^ n - n / 2 - 1.25` (expressed cleanly in `ℕ` as
`4 * size ≤ 9 * 3 ^ n - 2 * n - 5` and in `ℝ` as `size ≤ 2.25 * 3 ^ n - n / 2 - 1.25`). -/
public theorem thm25_mux_depth_size (n : ℕ) (hn : 1 ≤ n) :
    ∃ F : Formula Boolean.signature (n + 2 ^ n),
      IsHazardFree F (mux n) ∧
      deMorganDepth F ≤ 2 * n + 1 ∧
      4 * deMorganLeafCount F ≤ 9 * 3 ^ n - 2 * n - 5 ∧
      (deMorganLeafCount F : ℝ) ≤ (2.25 : ℝ) * 3 ^ n - (n : ℝ) / 2 - 1.25 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let q : HFKWProtocol ((m + 1) + 2 ^ (m + 1)) :=
    (muxAndExtProtoAux m).1.comap selPart selPart
  have hq : q.Solves DiffersStableAt
      {γ | IsImplicant (mux (m + 1)) γ} {δ | IsImplicate (mux (m + 1)) δ} := by
    intro γ hγ δ hδ
    rw [Protocol.run_comap]
    have hprime := (muxProto_extMuxProto_correct m).1 (selPart γ) (selPart δ)
    exact differsStableAt_mono
      (muxPrimeImp_instabLe_of_isImplicant hγ)
      (muxPrimeImp0_instabLe_of_isImplicate hδ)
      hprime
  let A : Set (TernaryString ((m + 1) + 2 ^ (m + 1))) := {γ | IsImplicant (mux (m + 1)) γ}
  let B : Set (TernaryString ((m + 1) + 2 ^ (m + 1))) := {δ | IsImplicate (mux (m + 1)) δ}
  have hA₁ : ofBitString '' {v | mux (m + 1) v = true} ⊆ A := by
    rintro _ ⟨v, hv, rfl⟩
    change IsImplicant (mux (m + 1)) (ofBitString v)
    rw [isImplicant_iff, hazardFreeExt_ofBitString, hv]
  have hB₁ : ofBitString '' {v | mux (m + 1) v = false} ⊆ B := by
    rintro _ ⟨v, hv, rfl⟩
    change IsImplicate (mux (m + 1)) (ofBitString v)
    rw [isImplicate_iff, hazardFreeExt_ofBitString, hv]
  obtain ⟨F, hFon, hdq, hlq⟩ := lemma30_limited hA₁ Set.Subset.rfl hB₁ Set.Subset.rfl hq
  have hF : IsHazardFree F (mux (m + 1)) :=
    (isHazardFree_iff_implicants_implicates F (mux (m + 1))).mpr
      ⟨fun γ hγ => (hFon.2 γ (Or.inl hγ)).trans hγ,
       fun δ hδ => (hFon.2 δ (Or.inr hδ)).trans hδ⟩
  have hdF : deMorganDepth F ≤ 2 * (m + 1) + 1 :=
    hdq.trans (by simpa [q] using (muxProto_extMuxProto_depth m).1)
  have hleafF : deMorganLeafCount F ≤ (seqST m).1 :=
    hlq.trans (by simpa [q, Protocol.leafCount_comap] using (muxProtoAux_leafCount m).1.le)
  have h4nat : 4 * deMorganLeafCount F ≤ 9 * 3 ^ (m + 1) - 2 * (m + 1) - 5 := by
    have := seqS_closed_form m
    omega
  have hreal : (deMorganLeafCount F : ℝ) ≤
      (2.25 : ℝ) * 3 ^ (m + 1) - ((m + 1 : ℕ) : ℝ) / 2 - 1.25 := by
    have hpow : ∀ k : ℕ, 2 * (k + 1) + 5 ≤ 9 * 3 ^ (k + 1) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        have h3 : 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
        have h1 : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by decide)
        linarith
    have hsub : 4 * deMorganLeafCount F + (2 * (m + 1) + 5) ≤ 9 * 3 ^ (m + 1) := by
      have := hpow m; omega
    have hcast : ((4 * deMorganLeafCount F + (2 * (m + 1) + 5) : ℕ) : ℝ) ≤
        ((9 * 3 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hsub
    push_cast at hcast ⊢
    linarith
  exact ⟨F, hF, hdF, h4nat, hreal⟩

end Papers.lipics_itcs_2023_74

end
