module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.LowerBoundsBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Well-Matchedness Reduction, Non-WLS Element Reductions, and Proof Counterexample (Section 5.2)

This module formalizes the element-language reduction infrastructure for Section 5.2 of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* Constant-depth reductions of `WellMatched` and context-word membership to `eqLang`.
* Non-weakly-length-synchronous case of Lemma `lemma reduction element`
  ($\varphi_L^{-1}(r) \le_{\mathrm{cd}} L$ and $L_e \le_{\mathrm{cd}} L$).
* Compiling 3-letter counterexample `lemma_reduction_element_proof_counterexample` refuting the
  paper's unguarded equivalences on non-well-matched inputs (the full unconditional Lemma
  `lemma reduction element` is completed in `Intermediate.lean`).

## Main definitions

* `ceVPAlphabet`, `ceLang`

## Main results

* `syntacticHom_toFunR_eq_iff`
* `wellMatched_cdReduces_eqLang`, `contextWord_cdReduces_eqLang`
* `preimageR_cdReduces_of_wellMatched_cdReduces`, `langOfElem_cdReduces_of_context_cdReduces`
* `preimageR_cdReduces_of_not_wls`, `langOfElem_cdReduces_of_not_wls`
* `lemma_reduction_element_proof_counterexample`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Syntactic horizontal congruence characterization -/

/-- Two well-matched words have the same image under $\varphi_L$ iff they are indistinguishable
under every context $c \in \mathrm{Con}(\Sigma)$ (for any $L \subseteq \Sigma^\triangle$). -/
theorem syntacticHom_toFunR_eq_iff {α : Type*} {V : VPAlphabet α} {L : Language α}
    (hLwm : ∀ w ∈ L, WellMatched V w) {u v : WellMatchedWord V} :
    (syntacticHom V L).toFunR u = (syntacticHom V L).toFunR v ↔
      ∀ c : Context V, (c.apply u).val ∈ L ↔ (c.apply v).val ∈ L := by
  constructor
  · intro heq c
    obtain ⟨_, F, hF⟩ := syntacticHom_recognizes hLwm
    rw [hF, hF, ← (syntacticHom V L).map_apply, ← (syntacticHom V L).map_apply, heq]
  · intro hall
    have hctx : contextEquiv V L (Context.ofLeft u) (Context.ofLeft v) := by
      intro χ z
      have h1 : ((χ * Context.ofLeft u).apply z).val = ((χ * Context.ofRight z).apply u).val := by
        simp [Context.apply_val, List.append_assoc]
      have h2 : ((χ * Context.ofLeft v).apply z).val = ((χ * Context.ofRight z).apply v).val := by
        simp [Context.apply_val, List.append_assoc]
      rw [h1, h2]
      exact hall (χ * Context.ofRight z)
    have hO := contextEquiv_iff_syntacticHom_eq.mp hctx
    have h1 := congrFun (congrArg Subtype.val hO) (1 : SyntacticR V L)
    rw [← (syntacticHom V L).toFunR.map_one, (syntacticHom V L).map_apply,
      (syntacticHom V L).map_apply] at h1
    have hu1 : (Context.ofLeft u).apply 1 = u :=
      WellMatchedWord.ext (by simp)
    have hv1 : (Context.ofLeft v).apply 1 = v :=
      WellMatchedWord.ext (by simp)
    rwa [hu1, hv1] at h1

/-! ### Well-matchedness reduction to $\mathsf{EQ}$ and non-wls element reductions -/

/-- Two-bit height encoding of a letter: `call ↦ (true, true)` (+2), `int ↦ (true, false)` (0),
`ret ↦ (false, false)` (-2). -/
private def letterHeightBit {α : Type*} (V : VPAlphabet α) (a : α) (b : Fin 2) : Bool :=
  match V.kind a, b.val with
  | .call, _ => true
  | .int, 0 => true
  | _, _ => false

/-- Weight of the 2-bit height encoding of a prefix `u` equals `u.length + heightDelta V u`. -/
private theorem weight_letterHeightBits {α : Type*} (V : VPAlphabet α) {r m : ℕ} (hm : m ≤ r)
    (w : Fin r → α) :
    (BitString.weight (fun j : Fin (2 * m) =>
      letterHeightBit V (w ⟨j.val / 2, by omega⟩) ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩) : ℤ) =
      (m : ℤ) + heightDelta V ((List.ofFn w).take m) := by
  induction m with
  | zero =>
    simp [BitString.weight, WellMatched.nil.heightDelta_eq_zero]
  | succ m ih =>
    have htake : (List.ofFn w).take (m + 1) = (List.ofFn w).take m ++ [w ⟨m, hm⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_ofFn]
    rw [htake, heightDelta_append, heightDelta_singleton]
    have hcard : BitString.weight (fun j : Fin (2 * (m + 1)) =>
        letterHeightBit V (w ⟨j.val / 2, by omega⟩) ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩) =
        BitString.weight (fun j : Fin (2 * m) =>
          letterHeightBit V (w ⟨j.val / 2, by omega⟩) ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩) +
        (if letterHeightBit V (w ⟨m, hm⟩) 0 = true then 1 else 0) +
        (if letterHeightBit V (w ⟨m, hm⟩) 1 = true then 1 else 0) := by
      simp only [BitString.weight, Finset.card_filter]
      have h1 : (2 * m) / 2 = m := by omega
      have h2 : (2 * m) % 2 = 0 := by omega
      have h3 : (2 * m + 1) / 2 = m := by omega
      have h4 : (2 * m + 1) % 2 = 1 := by omega
      have hcast : ∀ f : Fin (2 * (m + 1)) → ℕ,
          ∑ j : Fin (2 * (m + 1)), f j =
          (∑ j : Fin (2 * m), f ⟨j.val, by omega⟩) +
            f ⟨2 * m, by omega⟩ + f ⟨2 * m + 1, by omega⟩ := fun f => by
        have heq : ∑ j : Fin (2 * (m + 1)), f j =
            ∑ j : Fin (2 * m + 1 + 1), f ⟨j.val, by omega⟩ :=
          Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
        rw [heq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        rfl
      rw [hcast]
      congr 2
      · congr 1; simp [h1, h2]
      · simp [h3, h4]
    have hih := ih (Nat.le_of_succ_le hm)
    have hstep : (if letterHeightBit V (w ⟨m, hm⟩) 0 = true then (1 : ℤ) else 0) +
        (if letterHeightBit V (w ⟨m, hm⟩) 1 = true then (1 : ℤ) else 0) =
        1 + V.letterDelta (w ⟨m, hm⟩) := by
      unfold letterHeightBit; rw [VPAlphabet.letterDelta_eq]
      cases V.kind (w ⟨m, hm⟩) <;> decide
    rw [hcard]
    push_cast
    omega

/-- Testing well-matchedness reduces in constant depth to `majority`, hence to `eqLang`. -/
theorem wellMatched_cdReduces_eqLang {α : Type*} (V : VPAlphabet α) (Eα : AlphabetEncoding α) :
    CDReduces Eα boolEncoding ({ w | WellMatched V w } : Language α) eqLang := by
  classical
  let Lwm : Language α := { w | WellMatched V w }
  let K := 2 ^ Eα.width * (Eα.width + 1) + 1
  have hmaj : CDReducesBool (encodeLang Eα Lwm) (Language.ofSlices majority) := by
    refine ⟨6, fun n => n * K + (n + 2) * (2 * n * K + 3) + 4, fun n => 2 * n,
      by fun_prop, by fun_prop, fun n => ?_⟩
    by_cases hdiv : Eα.width ∣ n
    · obtain ⟨r, hr⟩ := hdiv
      have hmul : r * Eα.width = n := by rw [hr, Nat.mul_comm]
      have hr_le : r ≤ n := by have := Eα.pos; rw [hr]; exact Nat.le_mul_of_pos_left r this
      let validC : Circuit unboundedOracleSignature n 1 :=
        ((validEncodingCircuit Eα r).comp
          (Circuit.wiring Unbounded.signature (fun t => Fin.cast hmul t))).mapOp toUnboundedOracle
      let mkBit : ∀ (neg : Bool) (i : Fin r) (b : Fin 2), Circuit Unbounded.signature n 1 :=
        fun neg i b =>
          let fn : BitString Eα.width → Bool := fun v =>
            if h : ∃ a : α, Eα.encode a = v then
              let bit := letterHeightBit V (Classical.choose h) b
              if neg then !bit else bit
            else false
          (unboundedDNF fn (fun t => ⟨i.val * Eα.width + t.val, by
            have : i.val * Eα.width + t.val < r * Eα.width := by
              calc i.val * Eα.width + t.val < i.val * Eα.width + Eα.width :=
                    Nat.add_lt_add_left t.isLt _
                _ = (i.val + 1) * Eα.width := by ring
                _ ≤ r * Eα.width := Nat.mul_le_mul_right _ i.isLt
            omega⟩)).toCircuit
      let checkQ : Fin (r + 2) → Circuit unboundedOracleSignature n 1 := fun idx =>
        if hlt : idx.val ≤ r then
          let m := idx.val
          let bits : Fin (2 * m) → Circuit Unbounded.signature n 1 := fun j =>
            mkBit false ⟨j.val / 2, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
          (Circuit.oneGate (σ := unboundedOracleSignature) (.query (2 * m)) id).comp
            ((Circuit.pi bits).mapOp toUnboundedOracle)
        else
          let bits : Fin (2 * r) → Circuit Unbounded.signature n 1 := fun j =>
            mkBit true ⟨j.val / 2, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
          (Circuit.oneGate (σ := unboundedOracleSignature) (.query (2 * r)) id).comp
            ((Circuit.pi bits).mapOp toUnboundedOracle)
      let andC : Circuit unboundedOracleSignature n 1 :=
        ((Circuit.oneGate (σ := Unbounded.signature) (.and (r + 2)) id).mapOp
          toUnboundedOracle).comp (Circuit.pi checkQ)
      let fullC : Circuit unboundedOracleSignature n 1 :=
        Unbounded.binCircuit toUnboundedOracle (.and 2) rfl validC andC
      refine ⟨fullC, fun x => ?_, ?_, ?_, ?_, ?_⟩
      · funext o; rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff]
        simp only [fullC, Unbounded.eval_binCircuit_and, Bool.and_eq_true,
          Language.slice_eq_true_iff]
        rw [mem_encodeLang_iff]
        have hvalid : validC.eval (unboundedOracleInterp (Language.ofSlices majority)) x 0 = true ↔
            ∃ w : Fin r → α, List.ofFn x = encodeWord Eα (List.ofFn w) := by
          simp only [validC, Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_comp,
            eval_validEncodingCircuit]
          constructor <;> rintro ⟨w, hw⟩ <;>
            refine ⟨w, List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_⟩
          · have h1 := congrArg (fun l : List Bool => l[t]?) hw
            simp only [List.length_ofFn] at ht₁
            rw [List.getElem?_eq_getElem (by simp [hmul, ht₁]), List.getElem?_eq_getElem ht₂] at h1
            simpa using (Option.some.inj h1)
          · have h1 := congrArg (fun l : List Bool => l[t]?) hw
            simp only [List.length_ofFn] at ht₁
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem ht₂] at h1
            simpa using (Option.some.inj h1)
        have hmk : ∀ (w : Fin r → α), List.ofFn x = encodeWord Eα (List.ofFn w) →
            ∀ (neg : Bool) (i : Fin r) (b : Fin 2),
              (mkBit neg i b).eval Unbounded.interpretation x 0 =
                if neg then !letterHeightBit V (w i) b else letterHeightBit V (w i) b := by
          intro w hw neg i b
          dsimp only [mkBit]
          rw [Formula.eval_toCircuit, eval_unboundedDNF]
          have hlt : ∀ t : Fin Eα.width, i.val * Eα.width + t.val < n := fun t => by
            have : i.val * Eα.width + t.val < r * Eα.width := by
              calc i.val * Eα.width + t.val < i.val * Eα.width + Eα.width :=
                    Nat.add_lt_add_left t.isLt _
                _ = (i.val + 1) * Eα.width := by ring
                _ ≤ r * Eα.width := Nat.mul_le_mul_right _ i.isLt
            omega
          have hbl : (fun t : Fin Eα.width => x ⟨i.val * Eα.width + t.val, hlt t⟩) =
              Eα.encode (w i) := by
            funext t
            have h1 := congrArg (fun l : List Bool => l[i.val * Eα.width + t.val]?) hw
            rw [List.getElem?_eq_getElem (by simp [hlt t]),
              List.getElem?_eq_getElem (by simp [hmul, hlt t]),
              List.getElem_ofFn, encodeWord_ofFn_getElem Eα w i t (by simp [hmul, hlt t])] at h1
            exact Option.some.inj h1
          have hex : ∃ a : α, Eα.encode a =
              (fun t : Fin Eα.width => x ⟨i.val * Eα.width + t.val, hlt t⟩) :=
            ⟨w i, hbl.symm⟩
          simp only [hex, ↓reduceDIte]
          have hch : Classical.choose hex = w i :=
            Eα.injective ((Classical.choose_spec hex).trans hbl)
          rw [hch]
        have hand : ∀ (w : Fin r → α), List.ofFn x = encodeWord Eα (List.ofFn w) →
            (andC.eval (unboundedOracleInterp (Language.ofSlices majority)) x 0 = true ↔
              WellMatched V (List.ofFn w)) := by
          intro w hw
          simp only [andC, Circuit.eval_comp, Circuit.eval_mapOp (I := Unbounded.interpretation),
            Circuit.eval_oneGate, Unbounded.interpretation_and, decide_eq_true_iff, Circuit.eval_pi,
            id_eq, wellMatched_iff_heightDelta]
          have hq_iff : ∀ idx : Fin (r + 2),
              (checkQ idx).eval (unboundedOracleInterp (Language.ofSlices majority)) x 0 = true ↔
                if hlt : idx.val ≤ r then 0 ≤ heightDelta V ((List.ofFn w).take idx.val)
                else heightDelta V (List.ofFn w) ≤ 0 := by
            intro idx
            dsimp only [checkQ]
            split_ifs with hlt
            · simp only [Circuit.eval_comp, Circuit.eval_oneGate, unboundedOracleInterp_query,
                Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_pi, id_eq,
                Language.slice_ofSlices, majority, threshold_eq_true_iff]
              have hfun : (fun j : Fin (2 * idx.val) =>
                  (mkBit false ⟨j.val / 2, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩).eval
                    Unbounded.interpretation x 0) =
                  fun j : Fin (2 * idx.val) =>
                    letterHeightBit V (w ⟨j.val / 2, by omega⟩)
                      ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩ := funext fun j => by
                simpa using hmk w hw false ⟨j.val / 2, by omega⟩
                  ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
              rw [hfun]
              have hwgt := weight_letterHeightBits V hlt w
              have hdiv2 : (2 * idx.val + 1) / 2 = idx.val := by omega
              rw [hdiv2]; omega
            · simp only [Circuit.eval_comp, Circuit.eval_oneGate, unboundedOracleInterp_query,
                Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_pi, id_eq,
                Language.slice_ofSlices, majority, threshold_eq_true_iff]
              let y : BitString (2 * r) := fun j =>
                letterHeightBit V (w ⟨j.val / 2, by omega⟩) ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
              have hfun : (fun j : Fin (2 * r) =>
                  (mkBit true ⟨j.val / 2, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩).eval
                    Unbounded.interpretation x 0) = fun j => !y j := funext fun j => by
                simpa [y] using hmk w hw true ⟨j.val / 2, by omega⟩
                  ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
              rw [hfun]
              have hneg_w : BitString.weight (fun j : Fin (2 * r) => !y j) + BitString.weight y =
                  2 * r := by
                simp only [BitString.weight, Finset.card_filter, ← Finset.sum_add_distrib]
                have h1 : ∀ j : Fin (2 * r),
                    (if y j = false then 1 else 0) + (if y j = true then 1 else 0) = 1 :=
                  fun j => by cases y j <;> rfl
                simp [h1]
              have hwgt : (BitString.weight y : ℤ) = (r : ℤ) + heightDelta V (List.ofFn w) := by
                have h0 := weight_letterHeightBits V (le_refl r) w
                rwa [List.take_of_length_le (by simp : (List.ofFn w).length ≤ r)] at h0
              have hdiv2 : (2 * r + 1) / 2 = r := by omega
              rw [hdiv2]; omega
          simp only [hq_iff]
          constructor
          · intro hall
            have hle0 : heightDelta V (List.ofFn w) ≤ 0 := by
              simpa using hall ⟨r + 1, by omega⟩
            have hge0 : 0 ≤ heightDelta V (List.ofFn w) := by
              have h := hall ⟨r, by omega⟩
              have hlen_w : (List.ofFn w).length ≤ r := by simp
              simp only [le_refl, ↓reduceDIte, List.take_of_length_le hlen_w] at h
              exact h
            refine ⟨by omega, fun p q hpq => ?_⟩
            have hplen : p.length ≤ r := by
              have := congrArg List.length hpq; simp at this; omega
            have hp : p = (List.ofFn w).take p.length := by
              have := congrArg (List.take p.length) hpq
              rw [List.take_left] at this; exact this.symm
            have h := hall ⟨p.length, by omega⟩
            simpa [hplen, ← hp] using h
          · rintro ⟨h0, hpref⟩ idx
            split_ifs with hlt
            · exact hpref ((List.ofFn w).take idx.val) ((List.ofFn w).drop idx.val)
                (List.take_append_drop _ _).symm
            · omega
        constructor
        · rintro ⟨hv, ha⟩
          obtain ⟨w, hw⟩ := hvalid.mp hv
          exact ⟨List.ofFn w, (hand w hw).mp ha, hw.symm⟩
        · rintro ⟨u, hu, huenc⟩
          have hulen : u.length = r := by
            have := congrArg List.length huenc
            simp only [encodeWord_length, List.length_ofFn, ← hmul] at this
            exact Nat.eq_of_mul_eq_mul_right Eα.pos this
          let w : Fin r → α := fun i => u[i.val]'(by omega)
          have huw : List.ofFn w = u := List.ext_getElem (by simp [hulen]) fun t _ _ => by simp [w]
          have hw : List.ofFn x = encodeWord Eα (List.ofFn w) := by rw [huw, huenc]
          exact ⟨hvalid.mpr ⟨w, hw⟩, (hand w hw).mpr (huw.symm ▸ hu)⟩
      · refine (Unbounded.depth_binCircuit_le _ rfl validC andC).trans ?_
        have hv : validC.depth ≤ 4 := by
          simp only [validC, Circuit.depth_mapOp]
          exact (Circuit.depth_comp_le _ _).trans
            (by rw [Circuit.depth_wiring]; exact depth_validEncodingCircuit_le Eα r)
        have ha : andC.depth ≤ 5 := by
          refine (Circuit.depth_comp_le _ _).trans ?_
          rw [Circuit.depth_mapOp, Circuit.depth_oneGate]
          have hpi : (Circuit.pi checkQ).depth ≤ 4 := Circuit.depth_pi_le checkQ fun idx => by
            dsimp only [checkQ]; split_ifs with hlt
            · refine (Circuit.depth_comp_le _ _).trans ?_
              rw [Circuit.depth_oneGate, Circuit.depth_mapOp]
              have hpi2 : (Circuit.pi fun j : Fin (2 * idx.val) =>
                  mkBit false ⟨j.val / 2, by omega⟩
                    ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩).depth ≤ 3 :=
                Circuit.depth_pi_le _ fun j =>
                  (Formula.depth_toCircuit_le _).trans (depth_unboundedDNF_le _ _)
              omega
            · refine (Circuit.depth_comp_le _ _).trans ?_
              rw [Circuit.depth_oneGate, Circuit.depth_mapOp]
              have hpi2 : (Circuit.pi fun j : Fin (2 * r) =>
                  mkBit true ⟨j.val / 2, by omega⟩
                    ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩).depth ≤ 3 :=
                Circuit.depth_pi_le _ fun j =>
                  (Formula.depth_toCircuit_le _).trans (depth_unboundedDNF_le _ _)
              omega
          omega
        omega
      · rw [Unbounded.size_binCircuit]
        have hv : validC.size ≤ r * K + 1 := by
          simp only [validC, Circuit.size_mapOp, Circuit.size_comp, Circuit.size_wiring, zero_add]
          exact size_validEncodingCircuit_le Eα r
        have hq : ∀ idx : Fin (r + 2), (checkQ idx).size ≤ 2 * n * K + 3 := fun idx => by
          dsimp only [checkQ]; split_ifs with hlt
          · simp only [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_mapOp, Circuit.size_pi]
            have hsum : ∑ j : Fin (2 * idx.val),
                (mkBit false ⟨j.val / 2, by omega⟩
                  ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩).size ≤ 2 * idx.val * K := by
              calc ∑ j : Fin (2 * idx.val),
                    (mkBit false ⟨j.val / 2, by omega⟩
                      ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩).size
                  ≤ ∑ _ : Fin (2 * idx.val), K := Finset.sum_le_sum fun j _ => by
                    dsimp only [mkBit]; rw [Formula.size_toCircuit]
                    exact size_unboundedDNF_le _ _
                _ = 2 * idx.val * K := by simp
            have hle : 2 * idx.val * K ≤ 2 * n * K := Nat.mul_le_mul_right K (by omega)
            exact Nat.add_le_add_right ((hsum.trans hle).trans (Nat.le_add_right _ 2)) 1
          · simp only [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_mapOp, Circuit.size_pi]
            have hsum : ∑ j : Fin (2 * r),
                (mkBit true ⟨j.val / 2, by omega⟩
                  ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩).size ≤ 2 * r * K := by
              calc ∑ j : Fin (2 * r),
                    (mkBit true ⟨j.val / 2, by omega⟩
                      ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩).size
                  ≤ ∑ _ : Fin (2 * r), K := Finset.sum_le_sum fun j _ => by
                    dsimp only [mkBit]; rw [Formula.size_toCircuit]
                    exact size_unboundedDNF_le _ _
                _ = 2 * r * K := by simp
            have hle : 2 * r * K ≤ 2 * n * K := Nat.mul_le_mul_right K (by omega)
            exact Nat.add_le_add_right ((hsum.trans hle).trans (Nat.le_add_right _ 2)) 1
        have ha : andC.size ≤ (n + 2) * (2 * n * K + 3) + 1 := by
          simp only [andC, Circuit.size_comp, Circuit.size_mapOp, Circuit.size_oneGate,
            Circuit.size_pi]
          have hsum : ∑ j : Fin (r + 2), (checkQ j).size ≤ (r + 2) * (2 * n * K + 3) :=
            (Finset.sum_le_sum fun j _ => hq j).trans (by simp)
          have hle : (r + 2) * (2 * n * K + 3) ≤ (n + 2) * (2 * n * K + 3) :=
            Nat.mul_le_mul_right _ (by omega)
          exact Nat.add_le_add_right (hsum.trans hle) 1
        have h1 : r * K ≤ n * K := Nat.mul_le_mul_right K hr_le
        dsimp only; omega
      · refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
          (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
        refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
          (oracleArityAtMost_pi fun idx => ?_)
        dsimp only [checkQ]; split_ifs with hlt
        · exact oracleArityAtMost_comp (oracleArityAtMost_oneGate_query _ _ (by omega))
            (oracleArityAtMost_mapOp _ _)
        · exact oracleArityAtMost_comp (oracleArityAtMost_oneGate_query _ _ (by omega))
            (oracleArityAtMost_mapOp _ _)
      · refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
        refine noOracleToOraclePath_comp_right (oracleFree_mapOp _)
          (noOracleToOraclePath_pi fun idx => ?_)
        dsimp only [checkQ]; split_ifs with hlt
        · exact noOracleToOraclePath_comp_left (noOracleToOraclePath_oneGate_query _ _)
            (oracleFree_mapOp _)
        · exact noOracleToOraclePath_comp_left (noOracleToOraclePath_oneGate_query _ _)
            (oracleFree_mapOp _)
    · refine ⟨Unbounded.constCircuit toUnboundedOracle false, fun x => ?_,
        (Unbounded.depth_constCircuit_le false).trans (by decide),
        by rw [Unbounded.size_constCircuit]; dsimp only; omega, oracleArityAtMost_mapOp _ _,
        noOracleToOraclePath_mapOp _⟩
      funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
      symm; rw [Bool.eq_false_iff]; intro hmem
      rw [Language.slice_eq_true_iff, mem_encodeLang_iff] at hmem
      obtain ⟨w, _, hwenc⟩ := hmem
      have hlen : w.length * Eα.width = n := by
        have := congrArg List.length hwenc; simpa [encodeWord_length] using this
      exact hdiv ⟨w.length, by rw [← hlen, Nat.mul_comm]⟩
  exact (cdReduces_iff _ _ _ _).mpr
    (by simpa [encodeLang_boolEncoding] using hmaj.trans majority_cdReduces_eqLang)

/-- Testing whether a marked word $w \in (\Sigma \sqcup \{\#\})^*$ is a valid context $u \# v$
with $uv \in \Sigma^\triangle$ reduces in constant depth to `eqLang`. -/
theorem contextWord_cdReduces_eqLang {α : Type*} (V : VPAlphabet α)
    (Eopt : AlphabetEncoding (Option α)) (Eα : AlphabetEncoding α) :
    CDReduces Eopt boolEncoding
      ({ w | ∃ c : Context V, w = c.left.map some ++ [none] ++ c.right.map some } :
        Language (Option α)) eqLang := by
  have hwrap := CDReduces.of_markedContextWrap Eopt Eα ({ w | WellMatched V w } : Language α)
    [] [] []
  have heq : ({ w : List (Option α) |
        ∃ c : Context V, w = c.left.map some ++ [none] ++ c.right.map some } :
        Language (Option α)) =
      ({ w | ∃ u v : List α,
        w = u.map some ++ [none] ++ v.map some ∧
          [] ++ u ++ [] ++ v ++ [] ∈ ({ w | WellMatched V w } : Language α) } :
        Language (Option α)) := by
    ext w; simp only [Set.mem_ofPred_eq, List.nil_append, List.append_nil]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c.left, c.right, rfl, c.wellMatched⟩
    · rintro ⟨u, v, rfl, huv⟩; exact ⟨⟨u, v, huv⟩, rfl⟩
  rw [heq]
  exact hwrap.trans (wellMatched_cdReduces_eqLang V Eα)

/-- Guarded first half of Lemma `lemma reduction element` (`longversion.tex:3366`):
if well-matchedness over `V` constant-depth reduces to `L`, then
$\varphi_L^{-1}(r) \le_{\mathrm{cd}} L$ for every $r \in R_L$. -/
theorem preimageR_cdReduces_of_wellMatched_cdReduces {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α} (Eα : AlphabetEncoding α)
    (hL : IsVPL V L) (hwm_red : CDReduces Eα Eα ({ w | WellMatched V w } : Language α) L)
    (r : SyntacticR V L) :
    CDReduces Eα Eα (preimageR V L r) L := by
  classical
  have hLwm : ∀ w ∈ L, WellMatched V w := fun _ hw => hL.wellMatched hw
  have hfinR := (finite_syntacticR_of_isVPL hL).1
  have : Fintype (SyntacticR V L) := Fintype.ofFinite _
  obtain ⟨w_r, hwr⟩ := (syntacticHom_surjective V L).1 r
  have hdist : ∀ r' : SyntacticR V L, r' ≠ r →
      ∃ c : Context V,
        ((c.apply w_r).val ∈ L) ↔
          ∀ w' : WellMatchedWord V, (syntacticHom V L).toFunR w' = r' → (c.apply w').val ∉ L := by
    intro r' hne
    obtain ⟨w', hw'⟩ := (syntacticHom_surjective V L).1 r'
    have hnot : ¬ ∀ c : Context V, (c.apply w_r).val ∈ L ↔ (c.apply w').val ∈ L := fun hall =>
      hne (hw'.symm.trans (((syntacticHom_toFunR_eq_iff hLwm).mpr hall).symm.trans hwr))
    push Not at hnot
    obtain ⟨c, hc⟩ := hnot
    refine ⟨c, ?_⟩
    have hiff : ∀ u : WellMatchedWord V, (syntacticHom V L).toFunR u = r' →
        ((c.apply u).val ∈ L ↔ (c.apply w').val ∈ L) := fun u hu =>
      (syntacticHom_toFunR_eq_iff hLwm).mp (hu.trans hw'.symm) c
    constructor
    · intro h1 u hu; rw [hiff u hu]; tauto
    · intro h2; have := h2 w' hw'; tauto
  let S : Finset (SyntacticR V L) := Finset.univ.filter (· ≠ r)
  let pickCtx : ∀ r' : SyntacticR V L, r' ≠ r → Context V := fun r' hne =>
    Classical.choose (hdist r' hne)
  let mkLang : Set (List α) → Language α := fun T => T
  let A : SyntacticR V L → Language α := fun r' =>
    if hne : r' ≠ r then
      let c := pickCtx r' hne
      let Lc : Language α := mkLang { w | c.left ++ w ++ c.right ∈ L }
      if (c.apply w_r).val ∈ L then Lc else Lcᶜ
    else ⊤
  have hA_red : ∀ r' ∈ S, CDReduces Eα Eα (A r') L := by
    intro r' hr'
    have hne : r' ≠ r := (Finset.mem_filter.mp hr').2
    dsimp only [A]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    let c := pickCtx r' hne
    have hLc : CDReduces Eα Eα (mkLang { w | c.left ++ w ++ c.right ∈ L }) L :=
      CDReduces.of_uniformHom Eα Eα c.left c.right 1 (fun a => [a]) (fun _ => rfl) fun w => by
        have hfm : w.flatMap (fun a => [a]) = w := by
          induction w with | nil => rfl | cons a t ih => simp [List.flatMap_cons, ih]
        simp only [hfm]; rfl
    by_cases hwrL : (c.apply w_r).val ∈ L
    · simpa only [c, hwrL, ↓reduceIte] using hLc
    · simpa only [c, hwrL, ↓reduceIte] using hLc.compl
  have heq : preimageR V L r =
      ({ w | WellMatched V w } : Language α) ⊓ ({ w | ∀ r' ∈ S, w ∈ A r' } : Language α) := by
    ext w
    change (∃ hwm : WellMatched V w, (syntacticHom V L).toFunR ⟨w, hwm⟩ = r) ↔
      WellMatched V w ∧ ∀ r' ∈ S, w ∈ A r'
    constructor
    · rintro ⟨hwm, hfr⟩
      refine ⟨hwm, fun r' hr' => ?_⟩
      have hne : r' ≠ r := (Finset.mem_filter.mp hr').2
      dsimp only [A]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      let c := pickCtx r' hne
      have hrel := (syntacticHom_toFunR_eq_iff hLwm).mp (hfr.trans hwr.symm) c
      by_cases hwrL : (c.apply w_r).val ∈ L
      · simp only [c, hwrL, ↓reduceIte]
        have h1 := hrel.mpr hwrL
        rwa [Context.apply_val] at h1
      · simp only [c, hwrL, ↓reduceIte]
        intro hwL
        apply hwrL
        exact hrel.mp (by rwa [Context.apply_val])
    · rintro ⟨hwm, hall⟩
      refine ⟨hwm, ?_⟩
      by_contra hne
      have hr'_mem : (syntacticHom V L).toFunR ⟨w, hwm⟩ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hmem := hall _ hr'_mem
      dsimp only [A] at hmem
      rw [dite_eq_left_of_eq_true (eq_true hne)] at hmem
      have hspec := Classical.choose_spec (hdist _ hne)
      let c := pickCtx _ hne
      by_cases hwrL : (c.apply w_r).val ∈ L
      · simp only [c, hwrL, ↓reduceIte] at hmem
        have hmem' : c.left ++ w ++ c.right ∈ L := hmem
        exact hspec.mp hwrL ⟨w, hwm⟩ rfl
          (by simpa [c, pickCtx, Context.apply_val] using hmem')
      · simp only [c, hwrL, ↓reduceIte] at hmem
        apply hmem
        by_contra hnotL
        apply hwrL
        exact hspec.mpr fun u hu => by
          have hrel := (syntacticHom_toFunR_eq_iff hLwm).mp hu c
          intro huL
          exact hnotL (by simpa [c, pickCtx, mkLang, Context.apply_val] using hrel.mp huL)
  rw [heq]
  exact hwm_red.inter (CDReduces.biInter_finset S A L hA_red)

/-- Guarded second half of Lemma `lemma reduction element` (`longversion.tex:3366`):
if valid-context membership reduces in constant depth to `L`, then $L_e \le_{\mathrm{cd}} L$
for every $e \in O_L$. -/
theorem langOfElem_cdReduces_of_context_cdReduces {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (Eopt : AlphabetEncoding (Option α)) (Eα : AlphabetEncoding α)
    (hL : IsVPL V L)
    (hctx_red : CDReduces Eopt Eα
      ({ w | ∃ c : Context V, w = c.left.map some ++ [none] ++ c.right.map some } :
        Language (Option α)) L)
    (e : (syntacticExtAlgebra V L).O) :
    CDReduces Eopt Eα (langOfElem V L e) L := by
  classical
  have hfinO := (finite_syntacticR_of_isVPL hL).2
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  obtain ⟨c_e, hce⟩ := (syntacticHom_surjective V L).2 e
  have hdist : ∀ e' : (syntacticExtAlgebra V L).O, e' ≠ e →
      ∃ (χ : Context V) (z : WellMatchedWord V),
        ((χ.apply (c_e.apply z)).val ∈ L) ↔
          ∀ c' : Context V, (syntacticHom V L).toFunO c' = e' →
            (χ.apply (c'.apply z)).val ∉ L := by
    intro e' hne
    obtain ⟨c', hc'⟩ := (syntacticHom_surjective V L).2 e'
    have hnot : ¬ contextEquiv V L c_e c' := fun heq =>
      hne (hc'.symm.trans ((contextEquiv_iff_syntacticHom_eq.mp heq).symm.trans hce))
    rw [contextEquiv_iff] at hnot
    push Not at hnot
    obtain ⟨χ, z, hχz⟩ := hnot
    simp only [Context.mul_apply] at hχz
    refine ⟨χ, z, ?_⟩
    have hiff : ∀ d : Context V, (syntacticHom V L).toFunO d = e' →
        ((χ.apply (d.apply z)).val ∈ L ↔ (χ.apply (c'.apply z)).val ∈ L) := fun d hd => by
      have := contextEquiv_iff_syntacticHom_eq.mpr (hd.trans hc'.symm) χ z
      simpa only [Context.mul_apply] using this
    constructor
    · intro h1 d hd; rw [hiff d hd]; tauto
    · intro h2; have := h2 c' hc'; tauto
  let S : Finset (syntacticExtAlgebra V L).O := Finset.univ.filter (· ≠ e)
  let mkLangOpt : Set (List (Option α)) → Language (Option α) := fun T => T
  let A : (syntacticExtAlgebra V L).O → Language (Option α) := fun e' =>
    if hne : e' ≠ e then
      let χ := Classical.choose (hdist e' hne)
      let z := Classical.choose (Classical.choose_spec (hdist e' hne))
      let Lw : Language (Option α) := mkLangOpt
        { w | ∃ u v : List α,
            w = u.map some ++ [none] ++ v.map some ∧ χ.left ++ u ++ z.val ++ v ++ χ.right ∈ L }
      if (χ.apply (c_e.apply z)).val ∈ L then Lw else Lwᶜ
    else ⊤
  have hA_red : ∀ e' ∈ S, CDReduces Eopt Eα (A e') L := by
    intro e' he'
    have hne : e' ≠ e := (Finset.mem_filter.mp he').2
    dsimp only [A]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    let χ := Classical.choose (hdist e' hne)
    let z := Classical.choose (Classical.choose_spec (hdist e' hne))
    by_cases hceL : (χ.apply (c_e.apply z)).val ∈ L
    · simp only [χ, z, hceL, ↓reduceIte]
      exact CDReduces.of_markedContextWrap Eopt Eα L _ _ _
    · simp only [χ, z, hceL, ↓reduceIte]
      exact (CDReduces.of_markedContextWrap Eopt Eα L _ _ _).compl
  have hsplit_eq : ∀ {u₁ v₁ u₂ v₂ : List α},
      u₁.map some ++ [none] ++ v₁.map some = u₂.map some ++ [none] ++ v₂.map some →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h
    have hlen : u₁.length = u₂.length := by
      by_contra hne
      wlog hlt : u₁.length < u₂.length generalizing u₁ v₁ u₂ v₂
      · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
      have hget := congrArg (fun l => l[u₁.length]?) h
      have hl : (u₁.map some ++ [none] ++ v₁.map some)[u₁.length]? = some none := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      have hr : (u₂.map some ++ [none] ++ v₂.map some)[u₁.length]? =
          some (some u₂[u₁.length]) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt]; rfl
      rw [hl, hr] at hget; cases hget
    have h' : u₁.map some ++ (none :: v₁.map some) = u₂.map some ++ (none :: v₂.map some) := by
      simpa [List.append_assoc] using h
    have ⟨h1, h2⟩ := List.append_inj h' (by simp [hlen])
    exact ⟨(List.map_injective_iff.mpr (Option.some_injective α)) h1,
      (List.map_injective_iff.mpr (Option.some_injective α)) (List.cons.inj h2).2⟩
  have heq : langOfElem V L e =
      ({ w | ∃ c : Context V, w = c.left.map some ++ [none] ++ c.right.map some } :
        Language (Option α)) ⊓
      ({ w | ∀ e' ∈ S, w ∈ A e' } : Language (Option α)) := by
    ext w
    change (∃ c : Context V, w = c.left.map some ++ [none] ++ c.right.map some ∧
        (syntacticHom V L).toFunO c = e) ↔
      (∃ c : Context V, w = c.left.map some ++ [none] ++ c.right.map some) ∧
        ∀ e' ∈ S, w ∈ A e'
    constructor
    · rintro ⟨c, rfl, hfc⟩
      refine ⟨⟨c, rfl⟩, fun e' he' => ?_⟩
      have hne : e' ≠ e := (Finset.mem_filter.mp he').2
      dsimp only [A]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      let χ := Classical.choose (hdist e' hne)
      let z := Classical.choose (Classical.choose_spec (hdist e' hne))
      have hrel := contextEquiv_iff_syntacticHom_eq.mpr (hfc.trans hce.symm) χ z
      simp only [Context.mul_apply, Context.apply_val, List.append_assoc] at hrel
      by_cases hceL : (χ.apply (c_e.apply z)).val ∈ L
      · simp only [χ, z, hceL, ↓reduceIte]
        have hceL' : χ.left ++ (c_e.left ++ (z.val ++ (c_e.right ++ χ.right))) ∈ L := by
          simpa [Context.apply_val, List.append_assoc] using hceL
        exact ⟨c.left, c.right, rfl, by simpa [χ, z, List.append_assoc] using hrel.mpr hceL'⟩
      · simp only [χ, z, hceL, ↓reduceIte]
        rintro ⟨u, v, huv, hmem⟩
        obtain ⟨hu, hv⟩ := hsplit_eq huv
        subst hu; subst hv
        have h1 := hrel.mp (by simpa [χ, z, List.append_assoc] using hmem)
        exact hceL (by simpa [Context.apply_val, List.append_assoc] using h1)
    · rintro ⟨⟨c, rfl⟩, hall⟩
      refine ⟨c, rfl, ?_⟩
      by_contra hne
      have he'_mem : (syntacticHom V L).toFunO c ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hmem := hall _ he'_mem
      dsimp only [A] at hmem
      rw [dite_eq_left_of_eq_true (eq_true hne)] at hmem
      let χ := Classical.choose (hdist _ hne)
      let z := Classical.choose (Classical.choose_spec (hdist _ hne))
      have hspec := Classical.choose_spec (Classical.choose_spec (hdist _ hne))
      by_cases hceL : (χ.apply (c_e.apply z)).val ∈ L
      · simp only [χ, z, hceL, ↓reduceIte] at hmem
        obtain ⟨u, v, huv, hLmem⟩ := hmem
        obtain ⟨hu, hv⟩ := hsplit_eq huv
        subst hu; subst hv
        exact hspec.mp hceL c rfl
          (by simpa [χ, z, mkLangOpt, Context.apply_val, List.append_assoc] using hLmem)
      · simp only [χ, z, hceL, ↓reduceIte] at hmem
        apply hmem
        refine ⟨c.left, c.right, rfl, ?_⟩
        by_contra hnotL
        apply hceL
        exact hspec.mpr fun d hd => by
          have hrel := contextEquiv_iff_syntacticHom_eq.mpr hd χ z
          intro hdL; apply hnotL
          have hdL' : ((χ * d).apply z).val ∈ L := by
            simpa [χ, z, Context.mul_apply] using hdL
          simpa [χ, z, mkLangOpt, Context.mul_apply, Context.apply_val, List.append_assoc] using
            hrel.mp hdL'
  rw [heq]
  exact hctx_red.inter (CDReduces.biInter_finset S A L hA_red)

/-- Non-weakly-length-synchronous case of Lemma `lemma reduction element` (first half). -/
theorem preimageR_cdReduces_of_not_wls {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α} (Eα : AlphabetEncoding α)
    (hL : IsVPL V L) (hnot : ¬ IsWeaklyLengthSynchronousVPL V L)
    (r : SyntacticR V L) :
    CDReduces Eα Eα (preimageR V L r) L :=
  preimageR_cdReduces_of_wellMatched_cdReduces Eα hL
    ((wellMatched_cdReduces_eqLang V Eα).trans
      (eqLang_cdReduces_of_not_wls Eα (fun _ hw => hL.wellMatched hw) hnot)) r

/-- Non-weakly-length-synchronous case of Lemma `lemma reduction element` (second half). -/
theorem langOfElem_cdReduces_of_not_wls {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (Eopt : AlphabetEncoding (Option α)) (Eα : AlphabetEncoding α)
    (hL : IsVPL V L) (hnot : ¬ IsWeaklyLengthSynchronousVPL V L)
    (e : (syntacticExtAlgebra V L).O) :
    CDReduces Eopt Eα (langOfElem V L e) L :=
  langOfElem_cdReduces_of_context_cdReduces Eopt Eα hL
    ((contextWord_cdReduces_eqLang V Eopt Eα).trans
      (eqLang_cdReduces_of_not_wls Eα (fun _ hw => hL.wellMatched hw) hnot)) e

/-! ### Compiling counterexample for unguarded equivalences in Lemma `lemma reduction element` -/

/-- Three-letter visibly pushdown alphabet `{0 (call), 1 (ret), 2 (int)}`. -/
@[expose] def ceVPAlphabet : VPAlphabet (Fin 3) where
  kind
    | ⟨0, _⟩ => .call
    | ⟨1, _⟩ => .ret
    | ⟨2, _⟩ => .int

/-- Witness language: well-matched words over `ceVPAlphabet` containing `2` where every occurrence
of `2` lies at stack height `≥ 1`. -/
@[expose] def ceLang : Language (Fin 3) :=
  { w | WellMatched ceVPAlphabet w ∧ (2 : Fin 3) ∈ w ∧
      ∀ p q : List (Fin 3), w = p ++ (2 : Fin 3) :: q → 1 ≤ heightDelta ceVPAlphabet p }

/-- Explicit witness refuting the unguarded equivalences (`longversion.tex:3394–3399` and
`longversion.tex:3424–3429`) in the proof of Lemma `lemma reduction element`:
over $\Sigma = \{a\text{ (call)}, b\text{ (ret)}, c\text{ (int)}\}$ and
$L = \{w \in \Sigma^\triangle \mid c \in w \text{ and every } c \text{ occurs at height } \ge 1\}$
(a VPL recognized by a 3-state DVPA), the non-well-matched word $w = bacba \notin \Sigma^\triangle$
is indistinguishable from the well-matched word $w_r = c$ under **every** context
$(u, v) \in \mathrm{Con}(\Sigma)$, even though $r = \varphi_L(c)$ is $\varphi_L(L)$-reachable
via $(a, b)$ ($a c b \in L$). Likewise, $(b a c b a, \varepsilon) \notin \mathrm{Con}(\Sigma)$
is indistinguishable from $(c, \varepsilon)$ under every outer context $(u', v')$ and inner
well-matched word $z \in \Sigma^\triangle$. -/
theorem lemma_reduction_element_proof_counterexample :
    let w_r : WellMatchedWord ceVPAlphabet := ⟨[2], .int (by decide)⟩
    let w_bad : List (Fin 3) := [1, 0, 2, 1, 0]
    IsVPL ceVPAlphabet ceLang ∧
    IsReachableR (syntacticExtAlgebra ceVPAlphabet ceLang)
      (syntacticAccept ceVPAlphabet ceLang) ((syntacticHom ceVPAlphabet ceLang).toFunR w_r) ∧
    ¬ WellMatched ceVPAlphabet w_bad ∧
    (∀ c : Context ceVPAlphabet,
      c.left ++ w_bad ++ c.right ∈ ceLang ↔ c.left ++ w_r.val ++ c.right ∈ ceLang) ∧
    (∀ (c : Context ceVPAlphabet) (z : WellMatchedWord ceVPAlphabet),
      c.left ++ w_bad ++ z.val ++ [] ++ c.right ∈ ceLang ↔
        c.left ++ w_r.val ++ z.val ++ [] ++ c.right ∈ ceLang) := by
  classical
  let A : DVPA ceVPAlphabet (Option Bool) Bool := {
    q0 := some false
    final := fun q => decide (q = some true)
    bot := false
    delta := fun q a γ =>
      match a with
      | ⟨0, _⟩ => (q, [true, γ])
      | ⟨1, _⟩ => (q, [])
      | ⟨2, _⟩ =>
        match q, γ with
        | some _, true => (some true, [γ])
        | _, _ => (none, [γ])
    call_spec := fun q a γ ha => by
      fin_cases a
      · exact ⟨q, true, by decide, rfl⟩
      · exact absurd ha (by decide)
      · exact absurd ha (by decide)
    ret_spec := fun q a γ ha => by
      fin_cases a
      · exact absurd ha (by decide)
      · exact ⟨q, rfl⟩
      · exact absurd ha (by decide)
    int_spec := fun q a γ ha => by
      fin_cases a
      · exact absurd ha (by decide)
      · exact absurd ha (by decide)
      · cases q <;> cases γ <;> exact ⟨_, rfl⟩
  }
  have hA_run : ∀ (w : List (Fin 3)) (q : Option Bool) (γ : Bool) (β : List Bool),
      (∀ p q', w = p ++ q' → 0 ≤ heightDelta ceVPAlphabet p) →
      heightDelta ceVPAlphabet w = 0 →
      (A.run q w (γ :: β)).2 = γ :: β ∧
      (A.run q w (γ :: β)).1 =
        if q = none then none
        else if ∃ p t, w = p ++ (2 : Fin 3) :: t ∧
            heightDelta ceVPAlphabet p = 0 ∧ γ = false then none
        else some ((q = some true) || decide ((2 : Fin 3) ∈ w)) := by
    have hmain : ∀ {val : List (Fin 3)} (hw : WellMatched ceVPAlphabet val)
        (q : Option Bool) (γ : Bool) (β : List Bool),
        A.run q val (γ :: β) =
          (if q = none then none
           else if ∃ p t, val = p ++ (2 : Fin 3) :: t ∧
               heightDelta ceVPAlphabet p = 0 ∧ γ = false then none
           else some ((q = some true) || decide ((2 : Fin 3) ∈ val)), γ :: β) := by
      intro val hw
      induction hw with
      | nil =>
        intro q γ β
        rw [DVPA.run_nil]
        cases q with
        | none => rfl
        | some b => cases b <;> simp
      | @int c hc =>
        intro q γ β
        have hc2 : c = 2 := by fin_cases c <;> simp [ceVPAlphabet, VPAlphabet.isInt_iff] at hc ⊢
        subst hc2
        rw [DVPA.run_cons_cons]
        cases q with
        | none => cases γ <;> simp [A, DVPA.run_nil]
        | some b =>
          cases γ with
          | false =>
            have hex : ∃ p t, [(2 : Fin 3)] = p ++ (2 : Fin 3) :: t ∧
                heightDelta ceVPAlphabet p = 0 :=
              ⟨[], [], rfl, WellMatched.nil.heightDelta_eq_zero⟩
            simp only [A, DVPA.run_nil, List.singleton_append, reduceCtorEq, ↓reduceIte,
              and_true, hex]
          | true => cases b <;> simp [A, DVPA.run_nil]
      | @wrap a b u ha hb hu ih =>
        intro q γ β
        have ha0 : a = 0 := by fin_cases a <;> simp [ceVPAlphabet, VPAlphabet.isCall_iff] at ha ⊢
        have hb1 : b = 1 := by fin_cases b <;> simp [ceVPAlphabet, VPAlphabet.isRet_iff] at hb ⊢
        subst ha0; subst hb1
        have h1 : [0] ++ u ++ [1] = 0 :: (u ++ [1]) := by simp
        rw [h1, DVPA.run_cons_cons]
        change A.run q (u ++ [1]) (true :: γ :: β) = _
        rw [DVPA.run_append, ih q true (γ :: β), DVPA.run_cons_cons]
        have hno_h0 : ¬ ∃ p t, (0 : Fin 3) :: (u ++ [1]) = p ++ (2 : Fin 3) :: t ∧
            heightDelta ceVPAlphabet p = 0 ∧ γ = false := by
          rintro ⟨p, t, hpt, hp0, _⟩
          cases p with
          | nil => cases hpt
          | cons x p' =>
            injection hpt with hx hrest; subst hx
            change u ++ [1] = p' ++ (2 : Fin 3) :: t at hrest
            have hlt : p'.length < u.length + 1 := by
              have := congrArg List.length hrest; simp at this; omega
            have hle : p'.length ≤ u.length := by omega
            have hp'_take : p' = u.take p'.length := by
              have := congrArg (List.take p'.length) hrest
              rw [List.take_left, List.take_append_of_le_length hle] at this
              exact this.symm
            have hnn := hu.prefix_heightDelta_nonneg p' (u.drop p'.length)
              (by conv_lhs => rw [← List.take_append_drop p'.length u, ← hp'_take])
            rw [heightDelta_cons] at hp0
            have h0 : ceVPAlphabet.letterDelta 0 = 1 := rfl
            omega
        have hmem2 : ((2 : Fin 3) ∈ (0 : Fin 3) :: (u ++ [1])) ↔ (2 : Fin 3) ∈ u := by
          simp [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
        cases q with
        | none => simp [A, DVPA.run_nil]
        | some s =>
          simp only [A, DVPA.run_nil, List.nil_append, reduceCtorEq, ↓reduceIte,
            Bool.true_eq_false, and_false, exists_false, hno_h0, hmem2]
      | @append u v hu hv ih1 ih2 =>
        intro q γ β
        rw [DVPA.run_append, ih1 q γ β, ih2 _ γ β]
        have hex_iff : (∃ p t, u ++ v = p ++ (2 : Fin 3) :: t ∧
              heightDelta ceVPAlphabet p = 0 ∧ γ = false) ↔
            (∃ p t, u = p ++ (2 : Fin 3) :: t ∧ heightDelta ceVPAlphabet p = 0 ∧ γ = false) ∨
            (∃ p t, v = p ++ (2 : Fin 3) :: t ∧ heightDelta ceVPAlphabet p = 0 ∧ γ = false) := by
          constructor
          · rintro ⟨p, t, hpt, hp0, hγ⟩
            by_cases hle : p.length < u.length
            · left
              have hp : p = u.take p.length := by
                have := congrArg (List.take p.length) hpt
                rw [List.take_left, List.take_append_of_le_length (le_of_lt hle)] at this
                exact this.symm
              have hdrop : u.drop p.length = (2 : Fin 3) :: (u.drop (p.length + 1)) := by
                have hget := congrArg (fun l => l[p.length]?) hpt
                rw [List.getElem?_append_left hle, List.getElem?_eq_getElem hle,
                  List.getElem?_append_right (le_refl _)] at hget
                simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
                rw [List.drop_eq_getElem_cons hle, hget]
              exact ⟨p, u.drop (p.length + 1),
                by rw [← hdrop]; conv_lhs => rw [← List.take_append_drop p.length u, ← hp],
                hp0, hγ⟩
            · right
              have hge : u.length ≤ p.length := Nat.le_of_not_lt hle
              have hp : p = u ++ p.drop u.length := by
                have htake : p.take u.length = u := by
                  have := congrArg (List.take u.length) hpt
                  rw [List.take_left, List.take_append_of_le_length hge] at this
                  exact this.symm
                conv_lhs => rw [← List.take_append_drop u.length p, htake]
              have hv_eq : v = p.drop u.length ++ (2 : Fin 3) :: t := by
                rw [hp, List.append_assoc] at hpt; exact List.append_cancel_left hpt
              have hp0' : heightDelta ceVPAlphabet (p.drop u.length) = 0 := by
                rw [hp, heightDelta_append, hu.heightDelta_eq_zero] at hp0; omega
              exact ⟨p.drop u.length, t, hv_eq, hp0', hγ⟩
          · rintro (⟨p, t, rfl, hp0, hγ⟩ | ⟨p, t, rfl, hp0, hγ⟩)
            · exact ⟨p, t ++ v, by simp [List.append_assoc], hp0, hγ⟩
            · exact ⟨u ++ p, t, by simp [List.append_assoc],
                by rw [heightDelta_append, hu.heightDelta_eq_zero, hp0]; rfl, hγ⟩
        cases q with
        | none => simp
        | some s =>
          by_cases h1 : ∃ p t, u = p ++ (2 : Fin 3) :: t ∧
              heightDelta ceVPAlphabet p = 0 ∧ γ = false
          · have h12 : ∃ p t, u ++ v = p ++ (2 : Fin 3) :: t ∧
                heightDelta ceVPAlphabet p = 0 ∧ γ = false := hex_iff.mpr (Or.inl h1)
            simp only [reduceCtorEq, ↓reduceIte, h1, h12]
          · by_cases h2 : ∃ p t, v = p ++ (2 : Fin 3) :: t ∧
                heightDelta ceVPAlphabet p = 0 ∧ γ = false
            · have h12 : ∃ p t, u ++ v = p ++ (2 : Fin 3) :: t ∧
                  heightDelta ceVPAlphabet p = 0 ∧ γ = false := hex_iff.mpr (Or.inr h2)
              simp only [reduceCtorEq, ↓reduceIte, h1, h2, h12]
            · have h12 : ¬ ∃ p t, u ++ v = p ++ (2 : Fin 3) :: t ∧
                  heightDelta ceVPAlphabet p = 0 ∧ γ = false := fun h => by
                rcases hex_iff.mp h with h' | h'
                · exact h1 h'
                · exact h2 h'
              simp only [reduceCtorEq, ↓reduceIte, h1, h2, h12]
              cases s <;> by_cases hm1 : (2 : Fin 3) ∈ u <;> by_cases hm2 : (2 : Fin 3) ∈ v <;>
                simp [hm1, hm2]
    intro w q γ β hpref h0
    have hw : WellMatched ceVPAlphabet w := wellMatched_iff_heightDelta.mpr ⟨h0, hpref⟩
    have := hmain hw q γ β
    rw [this]; exact ⟨rfl, rfl⟩
  have hL_eq : A.language = ceLang := by
    ext w
    constructor
    · intro hw
      have hwm := A.mem_language_wellMatched hw
      have hrun := hA_run w (some false) false []
        (fun p q hpq => hwm.prefix_heightDelta_nonneg p q hpq) hwm.heightDelta_eq_zero
      rw [DVPA.mem_language] at hw
      have h1 := hw.1
      change decide ((A.run (some false) w [false]).1 = some true) = true at h1
      rw [hrun.2] at h1
      by_cases hex : ∃ p t, w = p ++ (2 : Fin 3) :: t ∧ heightDelta ceVPAlphabet p = 0
      · simp only [reduceCtorEq, ↓reduceIte, and_true, hex] at h1
      · simp only [reduceCtorEq, ↓reduceIte, and_true, hex, decide_eq_true_eq,
          Option.some.injEq] at h1
        have hmem2 : (2 : Fin 3) ∈ w := by
          by_cases hm : (2 : Fin 3) ∈ w
          · exact hm
          · simp [hm] at h1
        refine ⟨hwm, hmem2, fun p q hpq => ?_⟩
        have hnn := hwm.prefix_heightDelta_nonneg p ((2 : Fin 3) :: q) hpq
        have hne0 : heightDelta ceVPAlphabet p ≠ 0 := fun hp0 => hex ⟨p, q, hpq, hp0⟩
        omega
    · rintro ⟨hwm, hmem2, hht⟩
      rw [DVPA.mem_language]
      have hrun := hA_run w (some false) false []
        (fun p q hpq => hwm.prefix_heightDelta_nonneg p q hpq) hwm.heightDelta_eq_zero
      have hno : ¬ ∃ p q, w = p ++ (2 : Fin 3) :: q ∧ heightDelta ceVPAlphabet p = 0 := by
        rintro ⟨p, q, hpq, hp0⟩
        have := hht p q hpq; omega
      refine ⟨?_, hrun.1⟩
      change decide ((A.run (some false) w [false]).1 = some true) = true
      rw [hrun.2]
      simp only [reduceCtorEq, ↓reduceIte, and_true, hno, hmem2, decide_true, Bool.or_true]
  have hvpl : IsVPL ceVPAlphabet ceLang :=
    ⟨Option Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance, A, hL_eq⟩
  have hreach : IsReachableR (syntacticExtAlgebra ceVPAlphabet ceLang)
      (syntacticAccept ceVPAlphabet ceLang)
      ((syntacticHom ceVPAlphabet ceLang).toFunR ⟨[2], .int (by decide)⟩) := by
    let c01 : Context ceVPAlphabet := Context.ofCallRet (by decide : ceVPAlphabet.IsCall 0)
      (by decide : ceVPAlphabet.IsRet 1)
    refine ⟨(syntacticHom ceVPAlphabet ceLang).toFunO c01,
      c01.apply ⟨[2], .int (by decide)⟩, ?_,
      ((syntacticHom ceVPAlphabet ceLang).map_apply _ _).symm⟩
    refine ⟨(c01.apply ⟨[2], .int (by decide)⟩).prop, by simp [c01],
      fun p q hpq => ?_⟩
    rw [Context.apply_val] at hpq
    simp only [c01, Context.ofCallRet_left, Context.ofCallRet_right, List.cons_append,
      List.nil_append] at hpq
    cases p with
    | nil => cases hpq
    | cons x p' =>
      cases p' with
      | nil =>
        injection hpq with hx _; subst hx
        rw [heightDelta_singleton]; decide
      | cons y p'' =>
        injection hpq with _ h2
        injection h2 with hy h3
        cases p'' with
        | nil => cases h3
        | cons _ _ => have := congrArg List.length h3; simp at this
  have hnot_wm : ¬ WellMatched ceVPAlphabet [1, 0, 2, 1, 0] := by
    intro h
    have hnn := h.prefix_heightDelta_nonneg [1] [0, 2, 1, 0] rfl
    have h1 : heightDelta ceVPAlphabet [1] = -1 := by
      rw [heightDelta_singleton]; rfl
    omega
  have hshared : ∀ (c : Context ceVPAlphabet) (z : WellMatchedWord ceVPAlphabet),
      c.left ++ [1, 0, 2, 1, 0] ++ z.val ++ c.right ∈ ceLang ↔
        c.left ++ [2] ++ z.val ++ c.right ∈ ceLang := by
    intro c z
    have hcu_nn : 0 ≤ heightDelta ceVPAlphabet c.left :=
      c.wellMatched.prefix_heightDelta_nonneg c.left c.right rfl
    have hz0 : heightDelta ceVPAlphabet z.val = 0 := z.prop.heightDelta_eq_zero
    have hc0 := c.wellMatched.heightDelta_eq_zero
    rw [heightDelta_append] at hc0
    by_cases hdu0 : heightDelta ceVPAlphabet c.left = 0
    · constructor
      · rintro ⟨hwm, _, _⟩
        have hnn := hwm.prefix_heightDelta_nonneg (c.left ++ [1])
          ([0, 2, 1, 0] ++ z.val ++ c.right) (by simp [List.append_assoc])
        rw [heightDelta_append, hdu0, heightDelta_singleton] at hnn
        have : ceVPAlphabet.letterDelta 1 = -1 := rfl
        omega
      · rintro ⟨_, _, hht⟩
        have h1 := hht c.left (z.val ++ c.right) (by simp [List.append_assoc])
        omega
    · have hdu_pos : 1 ≤ heightDelta ceVPAlphabet c.left := by omega
      have hbad_hd : heightDelta ceVPAlphabet [1, 0, 2, 1, 0] = 0 := by
        simp [heightDelta_cons, WellMatched.nil.heightDelta_eq_zero]; rfl
      have hgood_hd : heightDelta ceVPAlphabet [2] = 0 := by
        rw [heightDelta_singleton]; rfl
      have hwm_bad : WellMatched ceVPAlphabet (c.left ++ [1, 0, 2, 1, 0] ++ z.val ++ c.right) := by
        rw [wellMatched_iff_heightDelta]
        refine ⟨?_, fun p q hpq => ?_⟩
        · rw [heightDelta_append, heightDelta_append, heightDelta_append, hbad_hd, hz0]; omega
        by_cases h1 : p.length ≤ c.left.length
        · have hp : p = c.left.take p.length := by
            have := congrArg (List.take p.length) hpq
            rw [List.take_left, List.append_assoc, List.append_assoc,
              List.take_append_of_le_length h1] at this
            exact this.symm
          exact c.wellMatched.prefix_heightDelta_nonneg p (c.left.drop p.length ++ c.right)
            (by rw [← List.append_assoc]; conv_lhs =>
              rw [← List.take_append_drop p.length c.left, ← hp])
        · by_cases h2 : p.length ≤ c.left.length + 5
          · have hp : p = c.left ++
                ([1, 0, 2, 1, 0] : List (Fin 3)).take (p.length - c.left.length) := by
              have := congrArg (List.take p.length) hpq
              rw [List.take_left, List.append_assoc, List.append_assoc, List.take_append,
                List.take_of_length_le (by omega),
                List.take_append_of_le_length (by simp; omega)] at this
              exact this.symm
            rw [hp, heightDelta_append]
            have hk : p.length - c.left.length ≤ 5 := by omega
            have hstep : ∀ k ≤ 5, -1 ≤ heightDelta ceVPAlphabet
                (([1, 0, 2, 1, 0] : List (Fin 3)).take k) := fun k hk => by
              interval_cases k <;>
                simp [heightDelta_cons, WellMatched.nil.heightDelta_eq_zero,
                  VPAlphabet.letterDelta_eq, ceVPAlphabet]
            have := hstep _ hk; omega
          · by_cases h3 : p.length ≤ c.left.length + 5 + z.val.length
            · let k := p.length - (c.left.length + 5)
              have hp : p = c.left ++ [1, 0, 2, 1, 0] ++ z.val.take k := by
                have := congrArg (List.take p.length) hpq
                rw [List.take_left, List.append_assoc, List.take_append,
                  List.take_of_length_le (by simp; omega),
                  List.take_append_of_le_length (by simp; omega)] at this
                simpa [k, List.length_append] using this.symm
              rw [hp, heightDelta_append, heightDelta_append, hbad_hd]
              have hznn := z.prop.prefix_heightDelta_nonneg (z.val.take k) (z.val.drop k)
                (List.take_append_drop _ _).symm
              omega
            · let k := p.length - (c.left.length + 5 + z.val.length)
              have hp : p = c.left ++ [1, 0, 2, 1, 0] ++ z.val ++ c.right.take k := by
                have := congrArg (List.take p.length) hpq
                rw [List.take_left, List.take_append,
                  List.take_of_length_le (by simp; omega)] at this
                have hlen_l : (c.left ++ [1, 0, 2, 1, 0] ++ z.val).length =
                    c.left.length + 5 + z.val.length := by simp; omega
                rw [hlen_l] at this
                exact this.symm
              rw [hp, heightDelta_append, heightDelta_append, heightDelta_append, hbad_hd, hz0]
              have hcnn := c.wellMatched.prefix_heightDelta_nonneg (c.left ++ c.right.take k)
                (c.right.drop k) (by rw [List.append_assoc, List.take_append_drop])
              rw [heightDelta_append] at hcnn; omega
      have hwm_good : WellMatched ceVPAlphabet (c.left ++ [2] ++ z.val ++ c.right) := by
        have := (c.apply (⟨[2], .int (by decide)⟩ * z)).prop
        simpa [Context.apply_val, List.append_assoc] using this
      have hcond_iff : ∀ mid : List (Fin 3), heightDelta ceVPAlphabet mid = 0 →
          (∀ p q, mid = p ++ (2 : Fin 3) :: q → 0 ≤ heightDelta ceVPAlphabet p) →
          ((∀ p q, c.left ++ mid ++ z.val ++ c.right = p ++ (2 : Fin 3) :: q →
              1 ≤ heightDelta ceVPAlphabet p) ↔
            (∀ p q, c.left ++ c.right = p ++ (2 : Fin 3) :: q →
              1 ≤ heightDelta ceVPAlphabet p)) := by
        intro mid hmid0 hmid_nn
        constructor
        · intro hall p q hpq
          by_cases hle : p.length < c.left.length
          · have hp : p = c.left.take p.length := by
              have := congrArg (List.take p.length) hpq
              rw [List.take_left, List.take_append_of_le_length (le_of_lt hle)] at this
              exact this.symm
            have hdrop : c.left.drop p.length = 2 :: c.left.drop (p.length + 1) := by
              have hget := congrArg (fun l => l[p.length]?) hpq
              rw [List.getElem?_append_left hle, List.getElem?_eq_getElem hle,
                List.getElem?_append_right (le_refl _)] at hget
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
              rw [List.drop_eq_getElem_cons hle, hget]
            have hcl : c.left = p ++ 2 :: c.left.drop (p.length + 1) := by
              rw [← hdrop]; conv_lhs => rw [← List.take_append_drop p.length c.left, ← hp]
            exact hall p (c.left.drop (p.length + 1) ++ mid ++ z.val ++ c.right)
              (by (conv_lhs => rw [hcl]); simp [List.append_assoc])
          · have hge : c.left.length ≤ p.length := Nat.le_of_not_lt hle
            have hp : p = c.left ++ p.drop c.left.length := by
              have htake : p.take c.left.length = c.left := by
                have := congrArg (List.take c.left.length) hpq
                rw [List.take_left, List.take_append_of_le_length hge] at this
                exact this.symm
              conv_lhs => rw [← List.take_append_drop c.left.length p, htake]
            have hcr : c.right = p.drop c.left.length ++ 2 :: q := by
              rw [hp, List.append_assoc] at hpq; exact List.append_cancel_left hpq
            have h1 := hall (c.left ++ mid ++ z.val ++ p.drop c.left.length) q
              (by (conv_lhs => rw [hcr]); simp [List.append_assoc])
            rw [heightDelta_append, heightDelta_append, heightDelta_append, hmid0, hz0] at h1
            rw [hp, heightDelta_append]; omega
        · intro hall p q hpq
          by_cases h1 : p.length < c.left.length
          · have hp : p = c.left.take p.length := by
              have := congrArg (List.take p.length) hpq
              rw [List.take_left, List.append_assoc, List.append_assoc,
                List.take_append_of_le_length (le_of_lt h1)] at this
              exact this.symm
            have hdrop : c.left.drop p.length = 2 :: c.left.drop (p.length + 1) := by
              have hget := congrArg (fun l => l[p.length]?) hpq
              rw [List.append_assoc, List.append_assoc, List.getElem?_append_left h1,
                List.getElem?_eq_getElem h1, List.getElem?_append_right (le_refl _)] at hget
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
              rw [List.drop_eq_getElem_cons h1, hget]
            have hcl : c.left = p ++ 2 :: c.left.drop (p.length + 1) := by
              rw [← hdrop]; conv_lhs => rw [← List.take_append_drop p.length c.left, ← hp]
            exact hall p (c.left.drop (p.length + 1) ++ c.right)
              (by (conv_lhs => rw [hcl]); simp [List.append_assoc])
          · by_cases h2 : p.length < c.left.length + mid.length
            · let k := p.length - c.left.length
              have hp : p = c.left ++ mid.take k := by
                have := congrArg (List.take p.length) hpq
                rw [List.take_left, List.append_assoc, List.append_assoc, List.take_append,
                  List.take_of_length_le (by omega),
                  List.take_append_of_le_length (by omega)] at this
                exact this.symm
              have hdrop : mid.drop k = 2 :: mid.drop (k + 1) := by
                have hget := congrArg (fun l => l[p.length]?) hpq
                rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
                  List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
                  List.getElem?_append_right (le_refl _)] at hget
                simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
                rw [List.drop_eq_getElem_cons (by omega), hget]
              have hm_nn := hmid_nn (mid.take k) (mid.drop (k + 1))
                (by rw [← hdrop, List.take_append_drop])
              rw [hp, heightDelta_append]; omega
            · by_cases h3 : p.length < c.left.length + mid.length + z.val.length
              · let k := p.length - (c.left.length + mid.length)
                have hp : p = c.left ++ mid ++ z.val.take k := by
                  have := congrArg (List.take p.length) hpq
                  rw [List.take_left, List.append_assoc, List.take_append,
                    List.take_of_length_le (by simp; omega),
                    List.take_append_of_le_length (by simp; omega)] at this
                  simpa [k, List.length_append] using this.symm
                rw [hp, heightDelta_append, heightDelta_append, hmid0]
                have hznn := z.prop.prefix_heightDelta_nonneg (z.val.take k) (z.val.drop k)
                  (List.take_append_drop _ _).symm
                omega
              · let prefLen := c.left.length + mid.length + z.val.length
                have hp : p = c.left ++ mid ++ z.val ++ p.drop prefLen := by
                  have htake : p.take prefLen = c.left ++ mid ++ z.val := by
                    have := congrArg (List.take prefLen) hpq
                    rw [List.take_append_of_le_length (by simp [prefLen]; omega),
                      List.take_of_length_le (by simp [prefLen]; omega),
                      List.take_append_of_le_length (by dsimp [prefLen]; omega)] at this
                    exact this.symm
                  conv_lhs => rw [← List.take_append_drop prefLen p, htake]
                have hcr : c.right = p.drop prefLen ++ 2 :: q := by
                  rw [hp] at hpq
                  simp only [List.append_assoc] at hpq
                  exact List.append_cancel_left (List.append_cancel_left
                    (List.append_cancel_left hpq))
                have h1 := hall (c.left ++ p.drop prefLen) q (by rw [List.append_assoc, ← hcr])
                rw [hp, heightDelta_append, heightDelta_append, heightDelta_append, hmid0, hz0]
                rw [heightDelta_append] at h1; omega
      have hbad_nn : ∀ p q, ([1, 0, 2, 1, 0] : List (Fin 3)) = p ++ 2 :: q →
          0 ≤ heightDelta ceVPAlphabet p := by
        intro p q hpq
        have hlen : p.length < 5 := by have := congrArg List.length hpq; simp at this; omega
        have hp : p = ([1, 0, 2, 1, 0] : List (Fin 3)).take p.length := by
          have := congrArg (List.take p.length) hpq; rw [List.take_left] at this; exact this.symm
        have hget : ([1, 0, 2, 1, 0] : List (Fin 3))[p.length] = 2 := by
          have := congrArg (fun l => l[p.length]?) hpq
          rw [List.getElem?_eq_getElem hlen, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero] at this
          exact Option.some.inj this
        have hk : p.length = 2 := by
          revert hget; generalize p.length = k at hlen ⊢
          interval_cases k <;> simp
        rw [hp, hk]
        simp [heightDelta_cons, WellMatched.nil.heightDelta_eq_zero,
          VPAlphabet.letterDelta_eq, ceVPAlphabet]
      have hgood_nn : ∀ p q, ([2] : List (Fin 3)) = p ++ 2 :: q →
          0 ≤ heightDelta ceVPAlphabet p := by
        intro p q hpq
        cases p with
        | nil => rw [WellMatched.nil.heightDelta_eq_zero]
        | cons _ _ => have := congrArg List.length hpq; simp at this
      change (WellMatched ceVPAlphabet (c.left ++ [1, 0, 2, 1, 0] ++ z.val ++ c.right) ∧
        (2 : Fin 3) ∈ c.left ++ [1, 0, 2, 1, 0] ++ z.val ++ c.right ∧ _) ↔
        (WellMatched ceVPAlphabet (c.left ++ [2] ++ z.val ++ c.right) ∧
        (2 : Fin 3) ∈ c.left ++ [2] ++ z.val ++ c.right ∧ _)
      simp only [hwm_bad, hwm_good, true_and, List.mem_append, List.mem_cons, or_true, true_or]
      exact (hcond_iff [1, 0, 2, 1, 0] hbad_hd hbad_nn).trans
        (hcond_iff [2] hgood_hd hgood_nn).symm
  refine ⟨hvpl, hreach, hnot_wm, fun c => by
    simpa [List.append_assoc] using hshared c 1, fun c z => by
    simpa [List.append_assoc] using hshared c z⟩

end Papers.arxiv_2302_13116
