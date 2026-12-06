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


public import Papers.arxiv_2302_13116.IntermediateHill
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Reductions for $M_e$, Uncoloring Splits, and Lemma `L to old` (Section 5.4)

This module proves three core constant-depth reductions in Section 5.4 of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* `langMe_cdReduces_L`: direct reduction $M_e \le_{\mathrm{cd}} L$ for $\varphi_L(L)$-reachable
  $e \in O_L$ of a weakly length-synchronous VPL $L$.
* `uncolorSplit_cdReduces`: constant-depth uncoloring-split reduction on `UpsilonAlpha`.
* Lemma `L to old` (`langMe_cdReduces_biUnion_langOfElem`):
  $M_e \le_{\mathrm{cd}} \biguplus_{f \text{ reachable}} L_f$ (`longversion.tex:6083`).

## Main definitions

* `isLeftU`, `isRightU`

## Main results

* `langMe_cdReduces_L`, `uncolorSplit_cdReduces`, `langMe_cdReduces_biUnion_langOfElem`
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Direct WLS reduction $M_e \le_{\mathrm{cd}} L$ -/

private theorem opt_split_inj {α : Type*} {u₁ v₁ u₂ v₂ : List α}
    (h : u₁.map some ++ [none] ++ v₁.map some = u₂.map some ++ [none] ++ v₂.map some) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hlen : u₁.length = u₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hg := congrArg (fun l => l[u₁.length]?) h
      have hl : (u₁.map some ++ [none] ++ v₁.map some)[u₁.length]? = some none := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      have hr : (u₂.map some ++ [none] ++ v₂.map some)[u₁.length]? =
          some (some u₂[u₁.length]) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt]; rfl
      rw [hl, hr] at hg; cases hg
    · have hg := congrArg (fun l => l[u₂.length]?) h
      have hl : (u₁.map some ++ [none] ++ v₁.map some)[u₂.length]? =
          some (some u₁[u₂.length]) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
          List.getElem?_eq_getElem hgt]; rfl
      have hr : (u₂.map some ++ [none] ++ v₂.map some)[u₂.length]? = some none := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      rw [hl, hr] at hg; cases hg
  rw [List.append_assoc, List.append_assoc] at h
  have ⟨h1, h2⟩ := List.append_inj h (by simp [hlen])
  exact ⟨List.map_injective_iff.mpr (Option.some_injective α) h1,
    List.map_injective_iff.mpr (Option.some_injective α) (List.cons.inj h2).2⟩

/-- Direct constant-depth reduction $M_e \le_{\mathrm{cd}} L$ for every $\varphi_L(L)$-reachable
$e \in O_L$ of a weakly length-synchronous VPL $L$, without relying on Lemma
`lemma reduction element`. -/
theorem langMe_cdReduces_L {α : Type} [Finite α] {V : VPAlphabet α} {L : Language α}
    (hvpl : IsVPL V L) (hwls : IsWeaklyLengthSynchronousVPL V L)
    (Eopt : AlphabetEncoding (Option α)) (Eα : AlphabetEncoding α)
    {e : (syntacticExtAlgebra V L).O}
    (he_reach : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e) :
    CDReduces Eopt Eα (langMe V L e) L := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hLwm : ∀ w ∈ L, WellMatched V w := fun _ hw => hvpl.wellMatched hw
  obtain ⟨hfinR, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  have : Fintype (SyntacticR V L) := Fintype.ofFinite _
  have : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  let n : ℕ := extPumpingConst (SyntacticR V L)
  let ψ := (syntacticHom V L).toFunO
  let φ := (syntacticHom V L).toFunR
  let imO : Finset (syntacticExtAlgebra V L).O :=
    Finset.univ.filter fun g => ∃ c : Context V, ψ c = g
  let stabIm : Finset (syntacticExtAlgebra V L).O :=
    imO.filter fun f => e * f = e
  -- For each `f ∈ stabIm`, pick a preimage `cf` and an accepting outer context `(cOut, zf)`.
  let cfOf : ∀ f : (syntacticExtAlgebra V L).O, f ∈ stabIm → Context V := fun f hf =>
    Classical.choose (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
  have hcfOf : ∀ f (hf : f ∈ stabIm), ψ (cfOf f hf) = f := fun f hf =>
    Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
  have hreach_stab : ∀ (f : (syntacticExtAlgebra V L).O) (hf : f ∈ stabIm),
      ∃ (cOut : Context V) (z : WellMatchedWord V), ((cOut * cfOf f hf).apply z).val ∈ L := by
    intro f hf
    have heq : e * f = e := (Finset.mem_filter.mp hf).2
    have hf_reach : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) f :=
      IsReachableO.of_mul_left (heq.symm ▸ he_reach)
    obtain ⟨r, g, ⟨w_acc, hw_acc, hr_acc⟩⟩ := hf_reach
    obtain ⟨z, rfl⟩ := (syntacticHom_surjective V L).1 r
    obtain ⟨cOut, rfl⟩ := (syntacticHom_surjective V L).2 g
    refine ⟨cOut, z, ?_⟩
    obtain ⟨_, F, hF⟩ := syntacticHom_recognizes hLwm
    have hmem : (syntacticHom V L).toFunR ((cOut * cfOf f hf).apply z) ∈ F := by
      have : (syntacticHom V L).toFunR ((cOut * cfOf f hf).apply z) =
          (syntacticHom V L).toFunR w_acc := by
        rw [← (syntacticHom V L).map_apply, map_mul, hcfOf f hf]
        exact hr_acc.symm
      rw [this, ← hF]; exact hw_acc
    exact (hF _).mpr hmem
  -- For each `f ∈ stabIm` and `g ∈ imO` with `g ≠ f`, pick a distinguishing `(d, w)`.
  have hdist : ∀ (f : (syntacticExtAlgebra V L).O) (hf : f ∈ stabIm)
      (g : (syntacticExtAlgebra V L).O) (hg : g ∈ imO), g ≠ f →
      ∃ (d : Context V) (z : WellMatchedWord V),
        (((d * cfOf f hf).apply z).val ∈ L ↔
          ((d * Classical.choose (Finset.mem_filter.mp hg).2).apply z).val ∉ L) := by
    intro f hf g hg hne
    let cg := Classical.choose (Finset.mem_filter.mp hg).2
    have hcg : ψ cg = g := Classical.choose_spec (Finset.mem_filter.mp hg).2
    have hnot : ¬ contextEquiv V L (cfOf f hf) cg := by
      intro heq
      exact hne (hcg.symm.trans ((contextEquiv_iff_syntacticHom_eq.mp heq).symm.trans (hcfOf f hf)))
    rw [contextEquiv_iff] at hnot
    push Not at hnot
    obtain ⟨d, z, hdiff⟩ := hnot
    exact ⟨d, z, by tauto⟩
  let wrapL (d : Context V) (z : WellMatchedWord V) : Language (Option α) :=
    { w | ∃ u v : List α,
        w = u.map some ++ [none] ++ v.map some ∧ d.left ++ u ++ z.val ++ v ++ d.right ∈ L }
  let distLang (f : (syntacticExtAlgebra V L).O) (hf : f ∈ stabIm)
      (g : (syntacticExtAlgebra V L).O) : Language (Option α) :=
    if hg : g ∈ imO then
      if hne : g ≠ f then
        let d := Classical.choose (hdist f hf g hg hne)
        let z := Classical.choose (Classical.choose_spec (hdist f hf g hg hne))
        if ((d * cfOf f hf).apply z).val ∈ L then wrapL d z else (wrapL d z)ᶜ
      else ⊤
    else ⊤
  let psiF (f : (syntacticExtAlgebra V L).O) : Language (Option α) :=
    if hf : f ∈ stabIm then
      let cOut := Classical.choose (hreach_stab f hf)
      let zf := Classical.choose (Classical.choose_spec (hreach_stab f hf))
      wrapL cOut zf ⊓ { w | ∀ g ∈ imO, w ∈ distLang f hf g }
    else ⊥
  have hMe_eq : langMe V L e =
      hillBoundedContextLang V n ⊓ { w | ∃ f ∈ stabIm, w ∈ psiF f } := by
    ext w
    change w ∈ langMe V L e ↔ w ∈ hillBoundedContextLang V n ∧ ∃ f ∈ stabIm, w ∈ psiF f
    constructor
    · rintro ⟨c, rfl, hpos, hstab⟩
      have hbd := stairFactor_hills_le_of_weaklyLengthSynchronous hwls he_reach hstab hpos
      have hH := hillBounded_of_stair hpos hbd
      refine ⟨⟨c.left, c.right, rfl, hH.1, hH.2⟩, ψ c, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, rfl⟩⟩, hstab⟩
      · have hf : ψ c ∈ stabIm :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, rfl⟩⟩, hstab⟩
        simp only [psiF, hf, ↓reduceDIte]
        change _ ∧ ∀ g ∈ imO, _
        have hctx_eq : contextEquiv V L c (cfOf (ψ c) hf) :=
          contextEquiv_iff_syntacticHom_eq.mpr (hcfOf (ψ c) hf).symm
        refine ⟨?_, fun g hg => ?_⟩
        · let cOut := Classical.choose (hreach_stab (ψ c) hf)
          let zf := Classical.choose (Classical.choose_spec (hreach_stab (ψ c) hf))
          have hacc : ((cOut * cfOf (ψ c) hf).apply zf).val ∈ L :=
            Classical.choose_spec (Classical.choose_spec (hreach_stab (ψ c) hf))
          refine ⟨c.left, c.right, rfl, ?_⟩
          have hmem := (hctx_eq cOut zf).mpr hacc
          simpa [cOut, zf, Context.apply_val, Context.mul_left, Context.mul_right,
            List.append_assoc] using hmem
        · simp only [distLang, hg, ↓reduceDIte]
          split_ifs with hne hpos_d
          · refine ⟨c.left, c.right, rfl, ?_⟩
            have hmem := (hctx_eq _ _).mpr hpos_d
            simpa [Context.apply_val, Context.mul_left, Context.mul_right, List.append_assoc] using
              hmem
          · rintro ⟨u, v, huv, hL⟩
            obtain ⟨hu_eq, hv_eq⟩ := opt_split_inj huv.symm
            rw [hu_eq, hv_eq] at hL
            have hmem : ((Classical.choose (hdist (ψ c) hf g hg hne) * c).apply
                (Classical.choose (Classical.choose_spec (hdist (ψ c) hf g hg hne)))).val ∈ L := by
              simpa [Context.apply_val, Context.mul_left, Context.mul_right,
                List.append_assoc] using
                hL
            exact hpos_d ((hctx_eq _ _).mp hmem)
          · trivial
    · rintro ⟨⟨u, v, rfl, hu, hv⟩, f, hf, hpsi⟩
      simp only [psiF, hf, ↓reduceDIte] at hpsi
      obtain ⟨⟨u₁, v₁, huv₁, hacc⟩, hdist_ok⟩ := hpsi
      obtain ⟨hu_eq, hv_eq⟩ := opt_split_inj huv₁.symm
      rw [hu_eq, hv_eq] at hacc
      have hwm_big := hLwm _ hacc
      have hhd_big := hwm_big.heightDelta_eq_zero
      simp only [heightDelta_append] at hhd_big
      have hcOut_hd : heightDelta V (Classical.choose (hreach_stab f hf)).left +
          heightDelta V (Classical.choose (hreach_stab f hf)).right = 0 := by
        have := (Classical.choose (hreach_stab f hf)).wellMatched.heightDelta_eq_zero
        rwa [heightDelta_append] at this
      have hzf_hd : heightDelta V
          (Classical.choose (Classical.choose_spec (hreach_stab f hf))).val = 0 :=
        (Classical.choose (Classical.choose_spec (hreach_stab f hf))).prop.heightDelta_eq_zero
      have hsum : heightDelta V u + heightDelta V v = 0 := by omega
      obtain ⟨hwm_uv, hu_pos⟩ := wellMatched_of_hillBounded hu hv hsum
      let c : Context V := ⟨u, v, hwm_uv⟩
      have hψc : ψ c = f := by
        by_contra hne
        have hne' : ψ c ≠ f := hne
        have hg_im : ψ c ∈ imO := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, rfl⟩⟩
        have hok := hdist_ok (ψ c) hg_im
        simp only [distLang, hg_im, ↓reduceDIte] at hok
        let d := Classical.choose (hdist f hf (ψ c) hg_im hne')
        let z := Classical.choose (Classical.choose_spec (hdist f hf (ψ c) hg_im hne'))
        have hspec := Classical.choose_spec (Classical.choose_spec (hdist f hf (ψ c) hg_im hne'))
        have hctx_eq : contextEquiv V L c (Classical.choose (Finset.mem_filter.mp hg_im).2) :=
          contextEquiv_iff_syntacticHom_eq.mpr
            (Classical.choose_spec (Finset.mem_filter.mp hg_im).2).symm
        split_ifs at hok with hpos_d
        · obtain ⟨u₂, v₂, huv₂, hL₂⟩ := hok
          obtain ⟨hu2, hv2⟩ := opt_split_inj huv₂.symm
          rw [hu2, hv2] at hL₂
          have hmem_c : ((d * c).apply z).val ∈ L := by
            simpa [d, z, c, Context.apply_val, Context.mul_left, Context.mul_right,
              List.append_assoc] using hL₂
          exact (hspec.mp hpos_d) ((hctx_eq d z).mp hmem_c)
        · have hmem_cg : ((d * Classical.choose (Finset.mem_filter.mp hg_im).2).apply z).val ∈ L :=
            by_contra fun hnot => hpos_d (hspec.mpr hnot)
          have hmem_c : ((d * c).apply z).val ∈ L := (hctx_eq d z).mpr hmem_cg
          exact hok ⟨u, v, rfl, by
            simpa [d, z, c, Context.apply_val, Context.mul_left, Context.mul_right,
              List.append_assoc] using hmem_c⟩
      refine ⟨c, rfl, ?_, ?_⟩
      · rw [Context.delta_eq]; exact hu_pos
      · change e * ψ c = e; rw [hψc]; exact (Finset.mem_filter.mp hf).2
  rw [hMe_eq]
  refine CDReduces.inter (CDReducesBool.of_mem_AC0 (hillBoundedContextLang_inAC0 V n Eopt)) ?_
  refine CDReduces.biUnion_finset stabIm psiF L fun f hf => ?_
  simp only [psiF, hf, ↓reduceDIte]
  refine CDReduces.inter (CDReduces.of_markedContextWrap Eopt Eα L _ _ _) ?_
  refine CDReduces.biInter_finset imO (distLang f hf) L fun g hg => ?_
  simp only [distLang, hg, ↓reduceDIte]
  split_ifs with hne hpos_d
  · exact CDReduces.of_markedContextWrap Eopt Eα L _ _ _
  · exact (CDReduces.of_markedContextWrap Eopt Eα L _ _ _).compl
  · exact CDReduces.univ Eopt Eα L

/-! ### Lemma `L uncolor`: $N_e \le_{\mathrm{cd}} M_e$ (`longversion.tex:5950`) -/

/-- Left-half letter predicate on `UpsilonAlpha`: `.tilde _` or `.orig a` with `V.IsCall a`. -/
@[expose] def isLeftU {α : Type*} (V : VPAlphabet α) : UpsilonAlpha α → Prop
  | .tilde _ => True
  | .orig a => V.IsCall a
  | _ => False

/-- Right-half letter predicate on `UpsilonAlpha`: `.bar _` or `.orig b` with `V.IsRet b`. -/
@[expose] def isRightU {α : Type*} (V : VPAlphabet α) : UpsilonAlpha α → Prop
  | .bar _ => True
  | .orig b => V.IsRet b
  | _ => False

private noncomputable def uncolorInsertOutBit {α : Type*}
    (Eυ : AlphabetEncoding (UpsilonAlpha α)) (Eopt : AlphabetEncoding (Option α))
    {n r : ℕ} (hmul : r * Eυ.width = n) (pos : Fin r)
    (idx : Fin ((r + 1) * Eopt.width)) : Circuit Unbounded.signature n 1 := by
  classical
  let q : Fin (r + 1) := ⟨idx.val / Eopt.width,
    Nat.div_lt_of_lt_mul (Nat.mul_comm (r + 1) Eopt.width ▸ idx.isLt)⟩
  let b : Fin Eopt.width := ⟨idx.val % Eopt.width, Nat.mod_lt idx.val Eopt.pos⟩
  exact
    if h1 : q.val < pos.val then
      let src : Fin r := ⟨q.val, by omega⟩
      let fn : BitString Eυ.width → Bool := fun v =>
        if h : ∃ x : UpsilonAlpha α, Eυ.encode x = v then
          Eopt.encode (uncolorLeftLetter (Classical.choose h)) b
        else false
      (unboundedDNF fn fun t => ⟨src.val * Eυ.width + t.val, by
        calc src.val * Eυ.width + t.val < src.val * Eυ.width + Eυ.width :=
              Nat.add_lt_add_left t.isLt _
          _ = (src.val + 1) * Eυ.width := by ring
          _ ≤ r * Eυ.width := Nat.mul_le_mul_right _ src.isLt
          _ = n := hmul⟩).toCircuit
    else if h2 : q.val = pos.val then
      Unbounded.constCircuit (Signature.Hom.id _) (Eopt.encode none b)
    else
      let src : Fin r := ⟨q.val - 1, by omega⟩
      let fn : BitString Eυ.width → Bool := fun v =>
        if h : ∃ x : UpsilonAlpha α, Eυ.encode x = v then
          Eopt.encode (uncolorRightLetter (Classical.choose h)) b
        else false
      (unboundedDNF fn fun t => ⟨src.val * Eυ.width + t.val, by
        calc src.val * Eυ.width + t.val < src.val * Eυ.width + Eυ.width :=
              Nat.add_lt_add_left t.isLt _
          _ = (src.val + 1) * Eυ.width := by ring
          _ ≤ r * Eυ.width := Nat.mul_le_mul_right _ src.isLt
          _ = n := hmul⟩).toCircuit

theorem uncolorSplit_cdReduces {α : Type*} (V : VPAlphabet α)
    (Eυ : AlphabetEncoding (UpsilonAlpha α)) (Eopt : AlphabetEncoding (Option α))
    (B : Language (Option α)) :
    CDReduces Eυ Eopt
      ({ w | ∃ u v : List (UpsilonAlpha α),
          w = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
          (∀ x ∈ u, isLeftU V x) ∧ (∀ y ∈ v, isRightU V y) ∧
          u.map uncolorLeftLetter ++ [none] ++ v.map uncolorRightLetter ∈ B } :
        Language (UpsilonAlpha α)) B := by
  classical
  let Kυ := 2 ^ Eυ.width * (Eυ.width + 1) + 1
  refine ⟨7, fun n => n * Kυ + (n + 1) * (n * Kυ + (n + 1) * Eopt.width * Kυ + 6) + 4,
    fun n => (n + 1) * Eopt.width, by fun_prop, by fun_prop, fun n => ?_⟩
  by_cases hdiv : Eυ.width ∣ n ∧ 2 ≤ n / Eυ.width
  · obtain ⟨⟨r, hr⟩, hrpos⟩ := hdiv
    have hr_eq : n / Eυ.width = r := by rw [hr, Nat.mul_div_cancel_left r Eυ.pos]
    have hr2 : 2 ≤ r := hr_eq ▸ hrpos
    have hmul : r * Eυ.width = n := by rw [hr, Nat.mul_comm]
    have hr_le : r ≤ n := by have := Eυ.pos; rw [hr]; exact Nat.le_mul_of_pos_left r this
    let validC : Circuit unboundedOracleSignature n 1 :=
      ((validEncodingCircuit Eυ r).comp
        (Circuit.wiring Unbounded.signature (fun t => Fin.cast hmul t))).mapOp toUnboundedOracle
    let posBranch : Fin r → Circuit unboundedOracleSignature n 1 := fun pos =>
      if hpos : 0 < pos.val then
        let letterCheck : Fin r → Formula Unbounded.signature n := fun j =>
          let fn : BitString Eυ.width → Bool :=
            if j.val < pos.val then fun v => decide (∃ x, isLeftU V x ∧ Eυ.encode x = v)
            else fun v => decide (∃ y, isRightU V y ∧ Eυ.encode y = v)
          unboundedDNF fn fun t => ⟨j.val * Eυ.width + t.val, by
            calc j.val * Eυ.width + t.val < j.val * Eυ.width + Eυ.width :=
                  Nat.add_lt_add_left t.isLt _
              _ = (j.val + 1) * Eυ.width := by ring
              _ ≤ r * Eυ.width := Nat.mul_le_mul_right _ j.isLt
              _ = n := hmul⟩
        let posC : Circuit unboundedOracleSignature n 1 :=
          (Formula.gate (σ := Unbounded.signature) (.and r) letterCheck).toCircuit.mapOp
            toUnboundedOracle
        let qC : Circuit unboundedOracleSignature n 1 :=
          (Circuit.oneGate (σ := unboundedOracleSignature) (.query ((r + 1) * Eopt.width)) id).comp
            ((Circuit.pi (uncolorInsertOutBit Eυ Eopt hmul pos)).mapOp toUnboundedOracle)
        Unbounded.binCircuit toUnboundedOracle (.and 2) rfl posC qC
      else
        (Unbounded.constCircuit (Signature.Hom.id _) false).mapOp toUnboundedOracle
    let orC : Circuit unboundedOracleSignature n 1 :=
      ((Circuit.oneGate (σ := Unbounded.signature) (.or r) id).mapOp toUnboundedOracle).comp
        (Circuit.pi posBranch)
    let fullC : Circuit unboundedOracleSignature n 1 :=
      Unbounded.binCircuit toUnboundedOracle (.and 2) rfl validC orC
    have hbit_eval : ∀ (pos : Fin r) (x : BitString n) (w : Fin r → UpsilonAlpha α)
        (hblock : ∀ (j : Fin r) (t : Fin Eυ.width) (hlt : j.val * Eυ.width + t.val < n),
          x ⟨j.val * Eυ.width + t.val, hlt⟩ = Eυ.encode (w j) t),
        List.ofFn (fun idx : Fin ((r + 1) * Eopt.width) =>
          (uncolorInsertOutBit Eυ Eopt hmul pos idx).eval Unbounded.interpretation x 0) =
        encodeWord Eopt
          (((List.ofFn w).take pos.val).map uncolorLeftLetter ++ [none] ++
            ((List.ofFn w).drop pos.val).map uncolorRightLetter) := by
      intro pos x w hblock
      let outW : List (Option α) :=
        ((List.ofFn w).take pos.val).map uncolorLeftLetter ++ [none] ++
          ((List.ofFn w).drop pos.val).map uncolorRightLetter
      have hout_len : outW.length = r + 1 := by simp [outW]; omega
      refine List.ext_getElem (by rw [List.length_ofFn, encodeWord_length, hout_len])
        fun t ht₁ ht₂ => ?_
      simp only [List.length_ofFn] at ht₁
      let q : Fin (r + 1) := ⟨t / Eopt.width,
        Nat.div_lt_of_lt_mul (Nat.mul_comm (r + 1) Eopt.width ▸ ht₁)⟩
      let b : Fin Eopt.width := ⟨t % Eopt.width, Nat.mod_lt t Eopt.pos⟩
      have ht_eq : q.val * Eopt.width + b.val = t := by
        simpa [q, b, Nat.mul_comm] using Nat.div_add_mod t Eopt.width
      rw [List.getElem_ofFn]
      have hget := encodeWord_ofFn_getElem Eopt
        (fun j : Fin (r + 1) => outW[j.val]'(by omega)) q b
        (by rw [encodeWord_length, List.length_ofFn, ht_eq]; exact ht₁)
      have hlist_eq : List.ofFn (fun j : Fin (r + 1) => outW[j.val]'(by omega)) = outW :=
        List.ext_getElem (by simp [hout_len]) fun k _ _ => by rw [List.getElem_ofFn]
      have hrhs : (encodeWord Eopt outW)[t]'ht₂ = Eopt.encode (outW[q.val]'(by omega)) b := by
        have hget' : (encodeWord Eopt (List.ofFn fun j : Fin (r + 1) =>
            outW[j.val]'(by omega)))[t]'(by rw [hlist_eq]; exact ht₂) =
            Eopt.encode (outW[q.val]'(by omega)) b := by simpa only [ht_eq] using hget
        convert hget' using 1; simp only [hlist_eq]
      rw [hrhs]
      unfold uncolorInsertOutBit; dsimp only
      have hqv : t / Eopt.width = q.val := rfl
      have hbv : (⟨t % Eopt.width, Nat.mod_lt t Eopt.pos⟩ : Fin Eopt.width) = b := rfl
      simp only [hqv, hbv]
      split_ifs with h1 h2
      · rw [Formula.eval_toCircuit, eval_unboundedDNF]
        have hsrc : ∀ t' : Fin Eυ.width, q.val * Eυ.width + t'.val < n := fun t' => by
          calc q.val * Eυ.width + t'.val < q.val * Eυ.width + Eυ.width :=
                Nat.add_lt_add_left t'.isLt _
            _ = (q.val + 1) * Eυ.width := by ring
            _ ≤ r * Eυ.width := Nat.mul_le_mul_right _ (by omega)
            _ = n := hmul
        have hbl : (fun t' : Fin Eυ.width => x ⟨q.val * Eυ.width + t'.val, hsrc t'⟩) =
            Eυ.encode (w ⟨q.val, by omega⟩) := funext fun t' => hblock ⟨q.val, by omega⟩ t' _
        have hex : ∃ y : UpsilonAlpha α, Eυ.encode y =
            fun t' : Fin Eυ.width => x ⟨q.val * Eυ.width + t'.val, hsrc t'⟩ :=
          ⟨w ⟨q.val, by omega⟩, hbl.symm⟩
        simp only [hex, ↓reduceDIte]
        have hch : Classical.choose hex = w ⟨q.val, by omega⟩ :=
          Eυ.injective ((Classical.choose_spec hex).trans hbl)
        rw [hch]; congr 1
        dsimp only [outW]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_take,
          List.getElem_ofFn]
      · rw [Unbounded.eval_constCircuit]; congr 1
        dsimp only [outW]
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp [h2]
      · rw [Formula.eval_toCircuit, eval_unboundedDNF]
        have hsrc : ∀ t' : Fin Eυ.width, (q.val - 1) * Eυ.width + t'.val < n := fun t' => by
          calc (q.val - 1) * Eυ.width + t'.val < (q.val - 1) * Eυ.width + Eυ.width :=
                Nat.add_lt_add_left t'.isLt _
            _ = (q.val - 1 + 1) * Eυ.width := by ring
            _ ≤ r * Eυ.width := Nat.mul_le_mul_right _ (by omega)
            _ = n := hmul
        have hbl : (fun t' : Fin Eυ.width => x ⟨(q.val - 1) * Eυ.width + t'.val, hsrc t'⟩) =
            Eυ.encode (w ⟨q.val - 1, by omega⟩) :=
              funext fun t' => hblock ⟨q.val - 1, by omega⟩ t' _
        have hex : ∃ y : UpsilonAlpha α, Eυ.encode y =
            fun t' : Fin Eυ.width => x ⟨(q.val - 1) * Eυ.width + t'.val, hsrc t'⟩ :=
          ⟨w ⟨q.val - 1, by omega⟩, hbl.symm⟩
        simp only [hex, ↓reduceDIte]
        have hch : Classical.choose hex = w ⟨q.val - 1, by omega⟩ :=
          Eυ.injective ((Classical.choose_spec hex).trans hbl)
        rw [hch]; congr 1
        dsimp only [outW]
        rw [List.getElem_append_right (by simp; omega), List.getElem_map,
          List.getElem_drop, List.getElem_ofFn]
        congr 2; ext; simp only [List.length_append, List.length_map, List.length_take,
          List.length_ofFn, List.length_singleton, min_eq_left (le_of_lt pos.isLt)]; omega
    refine ⟨fullC, fun x => ?_, ?_, ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff]
      simp only [fullC, Unbounded.eval_binCircuit_and, Bool.and_eq_true, Language.slice_eq_true_iff]
      have hvalid : validC.eval (unboundedOracleInterp (encodeLang Eopt B)) x 0 = true ↔
          ∃ w : Fin r → UpsilonAlpha α, List.ofFn x = encodeWord Eυ (List.ofFn w) := by
        simp only [validC, Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_comp,
          eval_validEncodingCircuit]
        constructor <;> rintro ⟨w, hw⟩ <;>
          refine ⟨w, List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_⟩
        · have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp [hmul, ht₁]), List.getElem?_eq_getElem ht₂] at h1
          simpa using Option.some.inj h1
        · have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem ht₂] at h1
          simpa using Option.some.inj h1
      have hblock : ∀ (w : Fin r → UpsilonAlpha α), List.ofFn x = encodeWord Eυ (List.ofFn w) →
          ∀ (j : Fin r) (t : Fin Eυ.width) (hlt : j.val * Eυ.width + t.val < n),
            x ⟨j.val * Eυ.width + t.val, hlt⟩ = Eυ.encode (w j) t := by
        intro w hw j t hlt
        have h1 := congrArg (fun l : List Bool => l[j.val * Eυ.width + t.val]?) hw
        rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem?_eq_getElem (by simp [hmul,
          hlt]),
          List.getElem_ofFn, encodeWord_ofFn_getElem Eυ w j t (by simp [hmul, hlt])] at h1
        exact Option.some.inj h1
      have hor : ∀ (w : Fin r → UpsilonAlpha α), List.ofFn x = encodeWord Eυ (List.ofFn w) →
          (orC.eval (unboundedOracleInterp (encodeLang Eopt B)) x 0 = true ↔
            ∃ u v : List (UpsilonAlpha α),
              List.ofFn w = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
              (∀ y ∈ u, isLeftU V y) ∧ (∀ y ∈ v, isRightU V y) ∧
              u.map uncolorLeftLetter ++ [none] ++ v.map uncolorRightLetter ∈ B) := by
        intro w hw
        simp only [orC, Circuit.eval_comp, Circuit.eval_mapOp (I := Unbounded.interpretation),
          Circuit.eval_oneGate, Unbounded.interpretation_or, decide_eq_true_iff, Circuit.eval_pi,
          id_eq]
        constructor
        · rintro ⟨pos, hpos⟩
          dsimp only [posBranch] at hpos
          split_ifs at hpos with hpos0
          swap
          · simp [Circuit.eval_mapOp (I :=
            Unbounded.interpretation), Unbounded.eval_constCircuit] at hpos
          simp only [Unbounded.eval_binCircuit_and, Bool.and_eq_true,
            Circuit.eval_mapOp (I := Unbounded.interpretation), Formula.eval_toCircuit,
            Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
            eval_unboundedDNF, Circuit.eval_comp, Circuit.eval_oneGate,
            unboundedOracleInterp_query, Circuit.eval_pi, id_eq, Language.slice_eq_true_iff] at hpos
          obtain ⟨hchk, hq⟩ := hpos
          rw [hbit_eval pos x w (hblock w hw), encodeWord_mem_encodeLang] at hq
          refine ⟨(List.ofFn w).take pos.val, (List.ofFn w).drop pos.val,
            (List.take_append_drop _ _).symm,
            List.ne_nil_of_length_pos (by simp [hpos0]),
            List.ne_nil_of_length_pos (by simp [Nat.sub_pos_of_lt pos.isLt]), ?_, ?_, hq⟩
          · intro y hy
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
            simp only [List.length_take, List.length_ofFn, min_eq_left (le_of_lt pos.isLt)] at hk
            rw [List.getElem_take, List.getElem_ofFn]
            have h0 := hchk ⟨k, by omega⟩
            simp only [hk, ↓reduceIte, decide_eq_true_eq] at h0
            obtain ⟨z, hzL, hzE⟩ := h0
            have hzeq : z = w ⟨k, by omega⟩ :=
              Eυ.injective (hzE.trans (funext fun t => hblock w hw ⟨k, by omega⟩ t _))
            exact hzeq ▸ hzL
          · intro y hy
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
            simp only [List.length_drop, List.length_ofFn] at hk
            rw [List.getElem_drop, List.getElem_ofFn]
            have h0 := hchk ⟨pos.val + k, by omega⟩
            simp only [show ¬ (pos.val + k < pos.val) by omega, ↓reduceIte, decide_eq_true_eq] at h0
            obtain ⟨z, hzR, hzE⟩ := h0
            have hzeq : z = w ⟨pos.val + k, by omega⟩ :=
              Eυ.injective (hzE.trans (funext fun t => hblock w hw ⟨pos.val + k, by omega⟩ t _))
            exact hzeq ▸ hzR
        · rintro ⟨u, v, huv, hu_ne, hv_ne, huL, hvR, hB⟩
          have hlen : u.length + v.length = r := by
            have := congrArg List.length huv; simp at this; omega
          let pos : Fin r := ⟨u.length, by have := List.length_pos_of_ne_nil hv_ne; omega⟩
          have hpos0 : 0 < pos.val := List.length_pos_of_ne_nil hu_ne
          refine ⟨pos, ?_⟩
          simp only [posBranch, hpos0, ↓reduceDIte, Unbounded.eval_binCircuit_and, Bool.and_eq_true,
            Circuit.eval_mapOp (I := Unbounded.interpretation), Formula.eval_toCircuit,
            Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
            eval_unboundedDNF, Circuit.eval_comp, Circuit.eval_oneGate,
            unboundedOracleInterp_query, Circuit.eval_pi, id_eq, Language.slice_eq_true_iff]
          have htk : (List.ofFn w).take pos.val = u := by rw [huv]; exact List.take_left
          have hdr : (List.ofFn w).drop pos.val = v := by rw [huv]; exact List.drop_left
          refine ⟨fun j => ?_, ?_⟩
          · have hposv : pos.val = u.length := rfl
            split_ifs with hj
            · rw [decide_eq_true_eq]
              have hmem : w j ∈ u := by
                rw [← htk, List.mem_iff_getElem]
                exact ⟨j.val, by simp [hposv]; omega, by rw [List.getElem_take, List.getElem_ofFn]⟩
              exact ⟨w j, huL _ hmem, funext fun t => (hblock w hw j t _).symm⟩
            · rw [decide_eq_true_eq]
              have hmem : w j ∈ v := by
                rw [← hdr, List.mem_iff_getElem]
                exact ⟨j.val - u.length, by simp [hposv]; omega, by
                  rw [List.getElem_drop, List.getElem_ofFn]; congr 1; ext; dsimp only; omega⟩
              exact ⟨w j, hvR _ hmem, funext fun t => (hblock w hw j t _).symm⟩
          · rw [hbit_eval pos x w (hblock w hw), htk, hdr, encodeWord_mem_encodeLang]
            exact hB
      constructor
      · rintro ⟨hv, ho⟩
        obtain ⟨w, hw⟩ := hvalid.mp hv
        exact ⟨List.ofFn w, (hor w hw).mp ho, hw.symm⟩
      · rintro ⟨u, hu, huenc⟩
        have hulen : u.length = r := by
          have := congrArg List.length huenc
          simp only [encodeWord_length, List.length_ofFn, ← hmul] at this
          exact Nat.eq_of_mul_eq_mul_right Eυ.pos this
        let w : Fin r → UpsilonAlpha α := fun i => u[i.val]'(by omega)
        have huw : List.ofFn w = u := List.ext_getElem (by simp [hulen]) fun t _ _ => by simp [w]
        have hw : List.ofFn x = encodeWord Eυ (List.ofFn w) := by rw [huw, huenc]
        exact ⟨hvalid.mpr ⟨w, hw⟩, (hor w hw).mpr (huw.symm ▸ hu)⟩
    · refine (Unbounded.depth_binCircuit_le _ rfl validC orC).trans ?_
      have hv : validC.depth ≤ 4 := by
        simp only [validC, Circuit.depth_mapOp]
        exact (Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring]; exact depth_validEncodingCircuit_le Eυ r)
      have ho : orC.depth ≤ 6 := by
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [Circuit.depth_mapOp, Circuit.depth_oneGate]
        have hpi : (Circuit.pi posBranch).depth ≤ 5 := Circuit.depth_pi_le posBranch fun pos => by
          dsimp only [posBranch]
          split_ifs
          · refine (Unbounded.depth_binCircuit_le _ rfl _ _).trans ?_
            refine Nat.add_le_add_right (max_le ?_ ?_) 1
            · rw [Circuit.depth_mapOp]
              refine (Formula.depth_toCircuit_le _).trans ?_
              rw [Formula.depth]
              exact Nat.add_le_add_right (Finset.sup_le fun j _ => depth_unboundedDNF_le _ _) 1
            · refine (Circuit.depth_comp_le _ _).trans ?_
              rw [Circuit.depth_oneGate, Circuit.depth_mapOp]
              have hpi_b : (Circuit.pi (uncolorInsertOutBit Eυ Eopt hmul pos)).depth ≤ 3 :=
                Circuit.depth_pi_le _ fun idx => by
                  unfold uncolorInsertOutBit; dsimp only; split_ifs
                  · exact (Formula.depth_toCircuit_le _).trans (depth_unboundedDNF_le _ _)
                  · exact (Unbounded.depth_constCircuit_le _).trans (by decide)
                  · exact (Formula.depth_toCircuit_le _).trans (depth_unboundedDNF_le _ _)
              omega
          · rw [Circuit.depth_mapOp]; exact (Unbounded.depth_constCircuit_le _).trans (by decide)
        omega
      omega
    · rw [Unbounded.size_binCircuit]
      have hv : validC.size ≤ r * Kυ + 1 := by
        simp only [validC, Circuit.size_mapOp, Circuit.size_comp, Circuit.size_wiring, zero_add]
        exact size_validEncodingCircuit_le Eυ r
      have hpos_sz : ∀ pos : Fin r, (posBranch pos).size ≤
          r * Kυ + (r + 1) * Eopt.width * Kυ + 5 := by
        intro pos
        dsimp only [posBranch]
        split_ifs
        · rw [Unbounded.size_binCircuit]
          have hsum_chk : ∀ (f : Fin r → Formula Unbounded.signature n),
              (∀ j, (f j).size ≤ Kυ) →
              ((Formula.gate (σ := Unbounded.signature) (.and r) f).toCircuit.mapOp
                toUnboundedOracle).size ≤ r * Kυ + 1 := fun f hf => by
            rw [Circuit.size_mapOp, Formula.size_toCircuit, Formula.size]
            have hsum : ∑ j : Fin r, (f j).size ≤ r * Kυ := by
              calc _ ≤ ∑ _j : Fin r, Kυ := Finset.sum_le_sum fun j _ => hf j
                _ = r * Kυ := by simp
            exact Nat.add_le_add_right hsum 1
          have h2 : ((Circuit.oneGate (σ := unboundedOracleSignature)
              (.query ((r + 1) * Eopt.width)) id).comp
              ((Circuit.pi (uncolorInsertOutBit Eυ Eopt hmul pos)).mapOp
                toUnboundedOracle)).size ≤ (r + 1) * Eopt.width * Kυ + 1 := by
            rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_mapOp, Circuit.size_pi]
            have hsum : ∑ idx : Fin ((r + 1) * Eopt.width),
                (uncolorInsertOutBit Eυ Eopt hmul pos idx).size ≤
                (r + 1) * Eopt.width * Kυ := by
              calc _ ≤ ∑ _idx : Fin ((r + 1) * Eopt.width), Kυ := Finset.sum_le_sum fun idx _ => by
                    unfold uncolorInsertOutBit; dsimp only; split_ifs
                    · rw [Formula.size_toCircuit]; exact size_unboundedDNF_le _ _
                    · rw [Unbounded.size_constCircuit]; dsimp only [Kυ]; omega
                    · rw [Formula.size_toCircuit]; exact size_unboundedDNF_le _ _
                _ = (r + 1) * Eopt.width * Kυ := by simp
            exact Nat.add_le_add_right hsum 1
          exact (Nat.add_le_add_right (Nat.add_le_add (hsum_chk _ fun _ => size_unboundedDNF_le _ _)
            h2) 1).trans (by omega)
        · rw [Circuit.size_mapOp, Unbounded.size_constCircuit]; omega
      have ho : orC.size ≤ r * (r * Kυ + (r + 1) * Eopt.width * Kυ + 5) + 1 := by
        simp only [orC, Circuit.size_comp, Circuit.size_mapOp, Circuit.size_oneGate,
          Circuit.size_pi]
        have hsum : ∑ pos : Fin r, (posBranch pos).size ≤
            r * (r * Kυ + (r + 1) * Eopt.width * Kυ + 5) := by
          calc _ ≤ ∑ _pos : Fin r, (r * Kυ + (r + 1) * Eopt.width * Kυ + 5) :=
                Finset.sum_le_sum fun pos _ => hpos_sz pos
            _ = r * (r * Kυ + (r + 1) * Eopt.width * Kυ + 5) := by simp
        exact Nat.add_le_add_right hsum 1
      have hle1 : r * Kυ ≤ n * Kυ := Nat.mul_le_mul_right Kυ hr_le
      have hle2 : (r + 1) * Eopt.width * Kυ ≤ (n + 1) * Eopt.width * Kυ :=
        Nat.mul_le_mul_right Kυ (Nat.mul_le_mul_right Eopt.width (by omega))
      have hle3 : r * (r * Kυ + (r + 1) * Eopt.width * Kυ + 5) ≤
          (n + 1) * (n * Kυ + (n + 1) * Eopt.width * Kυ + 6) :=
        Nat.mul_le_mul (by omega) (by omega)
      dsimp only; omega
    · refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
      refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_pi fun pos => ?_)
      dsimp only [posBranch]
      split_ifs
      · refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
          (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
        refine oracleArityAtMost_comp ?_ (oracleArityAtMost_mapOp _ _)
        exact oracleArityAtMost_oneGate_query _ _ (Nat.mul_le_mul_right Eopt.width (by omega))
      · exact oracleArityAtMost_mapOp _ _
    · refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
      refine noOracleToOraclePath_comp_right (oracleFree_mapOp _)
        (noOracleToOraclePath_pi fun pos => ?_)
      dsimp only [posBranch]
      split_ifs
      · refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
        exact noOracleToOraclePath_comp_left (noOracleToOraclePath_oneGate_query _ _)
          (oracleFree_mapOp _)
      · exact noOracleToOraclePath_mapOp _
  · refine ⟨(Unbounded.constCircuit (Signature.Hom.id _) false).mapOp toUnboundedOracle,
      fun x => ?_,
      by rw [Circuit.depth_mapOp]; exact (Unbounded.depth_constCircuit_le _).trans (by decide),
      by rw [Circuit.size_mapOp, Unbounded.size_constCircuit]; dsimp only; omega,
      oracleArityAtMost_mapOp _ _, noOracleToOraclePath_mapOp _⟩
    funext o; rw [Subsingleton.elim o 0, single_apply,
      Circuit.eval_mapOp (I := Unbounded.interpretation), Unbounded.eval_constCircuit]
    symm; rw [Bool.eq_false_iff]; intro hmem
    rw [Language.slice_eq_true_iff] at hmem
    obtain ⟨w, ⟨u, v, rfl, hu, hv, _, _, _⟩, henc⟩ := hmem
    have hlen : (u.length + v.length) * Eυ.width = n := by
      have := congrArg List.length henc; simp [encodeWord_length] at this; linarith
    have hdvd : Eυ.width ∣ n := ⟨u.length + v.length, by rw [← hlen, Nat.mul_comm]⟩
    have hdiv_eq : n / Eυ.width = u.length + v.length := by
      rw [← hlen, Nat.mul_div_cancel _ Eυ.pos]
    have h1 := List.length_pos_of_ne_nil hu
    have h2 := List.length_pos_of_ne_nil hv
    exact hdiv ⟨hdvd, by omega⟩


/-! ### Lemma `L to old`: $M_e \le_{\mathrm{cd}} \biguplus_{f \text{ reachable}} L_f$
(`longversion.tex:6083`) -/

private theorem leftMarkedPrefix_cdReduces {α : Type*} (Eopt : AlphabetEncoding (Option α))
    (B : Language (Option α)) :
    CDReduces Eopt Eopt
      ({ w | ∃ u v : List α,
          w = u.map some ++ [none] ++ v.map some ∧ u.map some ++ [none] ∈ B } :
        Language (Option α)) B := by
  classical
  let Kopt := 2 ^ Eopt.width * (Eopt.width + 1) + 1
  refine ⟨7, fun len => len * Kopt + (len + 1) * (len * Kopt + 5) + 4,
    fun len => len, by fun_prop, by fun_prop, fun len => ?_⟩
  by_cases hdiv : Eopt.width ∣ len ∧ 1 ≤ len / Eopt.width
  · obtain ⟨⟨r, hr⟩, hrpos⟩ := hdiv
    have hr_eq : len / Eopt.width = r := by rw [hr, Nat.mul_div_cancel_left r Eopt.pos]
    have hr1 : 1 ≤ r := hr_eq ▸ hrpos
    have hmul : r * Eopt.width = len := by rw [hr, Nat.mul_comm]
    have hr_le : r ≤ len := by have := Eopt.pos; rw [hr]; exact Nat.le_mul_of_pos_left r this
    let validC : Circuit unboundedOracleSignature len 1 :=
      ((validEncodingCircuit Eopt r).comp
        (Circuit.wiring Unbounded.signature (fun t => Fin.cast hmul t))).mapOp toUnboundedOracle
    let posBranch : Fin r → Circuit unboundedOracleSignature len 1 := fun pos =>
      let letterCheck : Fin r → Formula Unbounded.signature len := fun j =>
        let fn : BitString Eopt.width → Bool :=
          if j = pos then fun v => decide (Eopt.encode none = v)
          else fun v => decide (∃ a : α, Eopt.encode (some a) = v)
        unboundedDNF fn fun t => ⟨j.val * Eopt.width + t.val, by
          calc j.val * Eopt.width + t.val < j.val * Eopt.width + Eopt.width :=
                Nat.add_lt_add_left t.isLt _
            _ = (j.val + 1) * Eopt.width := by ring
            _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ j.isLt
            _ = len := hmul⟩
      let posC : Circuit unboundedOracleSignature len 1 :=
        (Formula.gate (σ := Unbounded.signature) (.and r) letterCheck).toCircuit.mapOp
          toUnboundedOracle
      let qC : Circuit unboundedOracleSignature len 1 :=
        (Circuit.oneGate (σ := unboundedOracleSignature)
          (.query ((pos.val + 1) * Eopt.width)) id).comp
          (Circuit.wiring unboundedOracleSignature fun t : Fin ((pos.val + 1) * Eopt.width) =>
            ⟨t.val, by
              calc t.val < (pos.val + 1) * Eopt.width := t.isLt
                _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ pos.isLt
                _ = len := hmul⟩)
      Unbounded.binCircuit toUnboundedOracle (.and 2) rfl posC qC
    let orC : Circuit unboundedOracleSignature len 1 :=
      ((Circuit.oneGate (σ := Unbounded.signature) (.or r) id).mapOp toUnboundedOracle).comp
        (Circuit.pi posBranch)
    let fullC : Circuit unboundedOracleSignature len 1 :=
      Unbounded.binCircuit toUnboundedOracle (.and 2) rfl validC orC
    refine ⟨fullC, fun x => ?_, ?_, ?_, ?_, ?_⟩
    · funext o; rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff]
      simp only [fullC, Unbounded.eval_binCircuit_and, Bool.and_eq_true, Language.slice_eq_true_iff]
      have hvalid : validC.eval (unboundedOracleInterp (encodeLang Eopt B)) x 0 = true ↔
          ∃ w : Fin r → Option α, List.ofFn x = encodeWord Eopt (List.ofFn w) := by
        simp only [validC, Circuit.eval_mapOp (I := Unbounded.interpretation), Circuit.eval_comp,
          eval_validEncodingCircuit]
        constructor <;> rintro ⟨w, hw⟩ <;>
          refine ⟨w, List.ext_getElem (by simp [hmul]) fun t ht₁ ht₂ => ?_⟩
        · have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp [hmul, ht₁]), List.getElem?_eq_getElem ht₂] at h1
          simpa using Option.some.inj h1
        · have h1 := congrArg (fun l : List Bool => l[t]?) hw
          simp only [List.length_ofFn] at ht₁
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem ht₂] at h1
          simpa using Option.some.inj h1
      have hblock : ∀ (w : Fin r → Option α), List.ofFn x = encodeWord Eopt (List.ofFn w) →
          ∀ (j : Fin r) (t : Fin Eopt.width) (hlt : j.val * Eopt.width + t.val < len),
            x ⟨j.val * Eopt.width + t.val, hlt⟩ = Eopt.encode (w j) t := by
        intro w hw j t hlt
        have h1 := congrArg (fun l : List Bool => l[j.val * Eopt.width + t.val]?) hw
        rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem?_eq_getElem (by simp [hmul,
          hlt]),
          List.getElem_ofFn, encodeWord_ofFn_getElem Eopt w j t (by simp [hmul, hlt])] at h1
        exact Option.some.inj h1
      have hpref_enc : ∀ (w : Fin r → Option α), List.ofFn x = encodeWord Eopt (List.ofFn w) →
          ∀ (pos : Fin r),
          List.ofFn (fun t : Fin ((pos.val + 1) * Eopt.width) => x ⟨t.val, by
            calc t.val < (pos.val + 1) * Eopt.width := t.isLt
              _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ pos.isLt
              _ = len := hmul⟩) =
          encodeWord Eopt ((List.ofFn w).take (pos.val + 1)) := by
        intro w hw pos
        refine List.ext_getElem (by simp [encodeWord_length]) fun t ht₁ ht₂ => ?_
        simp only [List.length_ofFn] at ht₁
        rw [List.getElem_ofFn]
        let q : Fin (pos.val + 1) := ⟨t / Eopt.width,
          Nat.div_lt_of_lt_mul (Nat.mul_comm (pos.val + 1) Eopt.width ▸ ht₁)⟩
        let b : Fin Eopt.width := ⟨t % Eopt.width, Nat.mod_lt t Eopt.pos⟩
        have ht_eq : q.val * Eopt.width + b.val = t := by
          simpa [q, b, Nat.mul_comm] using Nat.div_add_mod t Eopt.width
        have htk : List.ofFn (fun j : Fin (pos.val + 1) => w ⟨j.val, by omega⟩) =
            (List.ofFn w).take (pos.val + 1) :=
          List.ext_getElem (by simp) fun k _ _ => by
            rw [List.getElem_ofFn, List.getElem_take, List.getElem_ofFn]
        have hget := encodeWord_ofFn_getElem Eopt
          (fun j : Fin (pos.val + 1) => w ⟨j.val, by omega⟩) q b
          (by rw [encodeWord_length, List.length_ofFn, ht_eq]; exact ht₁)
        have hrhs : (encodeWord Eopt ((List.ofFn w).take (pos.val + 1)))[t]'ht₂ =
            Eopt.encode (w ⟨q.val, by omega⟩) b := by
          have hget' : (encodeWord Eopt (List.ofFn fun j : Fin (pos.val + 1) =>
              w ⟨j.val, by omega⟩))[t]'(by rw [htk]; exact ht₂) =
              Eopt.encode (w ⟨q.val, by omega⟩) b := by simpa only [ht_eq] using hget
          convert hget' using 1; simp only [htk]
        rw [hrhs]
        have hqlt : q.val * Eopt.width + b.val < len := by
          rw [ht_eq]
          calc t < (pos.val + 1) * Eopt.width := ht₁
            _ ≤ r * Eopt.width := Nat.mul_le_mul_right _ pos.isLt
            _ = len := hmul
        simpa [ht_eq] using hblock w hw ⟨q.val, by omega⟩ b hqlt
      have hor : ∀ (w : Fin r → Option α), List.ofFn x = encodeWord Eopt (List.ofFn w) →
          (orC.eval (unboundedOracleInterp (encodeLang Eopt B)) x 0 = true ↔
            ∃ u v : List α,
              List.ofFn w = u.map some ++ [none] ++ v.map some ∧ u.map some ++ [none] ∈ B) := by
        intro w hw
        simp only [orC, Circuit.eval_comp, Circuit.eval_mapOp (I := Unbounded.interpretation),
          Circuit.eval_oneGate, Unbounded.interpretation_or, decide_eq_true_iff, Circuit.eval_pi,
          id_eq]
        constructor
        · rintro ⟨pos, hpos⟩
          simp only [posBranch, Unbounded.eval_binCircuit_and, Bool.and_eq_true,
            Circuit.eval_mapOp (I := Unbounded.interpretation), Formula.eval_toCircuit,
            Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
            eval_unboundedDNF, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_wiring,
            unboundedOracleInterp_query, id_eq, Language.slice_eq_true_iff] at hpos
          obtain ⟨hchk, hq⟩ := hpos
          have hw_pos : w pos = none := by
            have h0 := hchk pos; simp only [↓reduceIte, decide_eq_true_eq] at h0
            exact Eopt.injective ((funext fun t => (hblock w hw pos t _).symm).trans h0.symm)
          have hw_ne : ∀ j : Fin r, j ≠ pos → ∃ a : α, w j = some a := fun j hj => by
            have h0 := hchk j; simp only [hj, ↓reduceIte, decide_eq_true_eq] at h0
            obtain ⟨a, ha⟩ := h0
            exact ⟨a, Eopt.injective ((funext fun t => (hblock w hw j t _).symm).trans ha.symm)⟩
          let uf : Fin pos.val → α := fun i =>
            Classical.choose (hw_ne ⟨i.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          let vf : Fin (r - 1 - pos.val) → α := fun j =>
            Classical.choose (hw_ne ⟨pos.val + 1 + j.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          have huf : ∀ i : Fin pos.val, w ⟨i.val, by omega⟩ = some (uf i) := fun i =>
            Classical.choose_spec (hw_ne ⟨i.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          have hvf : ∀ j : Fin (r - 1 - pos.val), w ⟨pos.val + 1 + j.val, by omega⟩ = some (vf j) :=
            fun j => Classical.choose_spec (hw_ne ⟨pos.val + 1 + j.val, by omega⟩ (fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega))
          have hw_eq : List.ofFn w =
              (List.ofFn uf).map some ++ [none] ++ (List.ofFn vf).map some := by
            refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ => ?_
            rw [List.getElem_ofFn]
            by_cases hlt : t < pos.val
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_ofFn]
              exact huf ⟨t, hlt⟩
            · by_cases heq : t = pos.val
              · rw [List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_ofFn, heq, Nat.sub_self,
                  List.getElem_singleton]
                exact hw_pos
              · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_ofFn]
                have := hvf ⟨t - (pos.val + 1), by simp at ht₁; omega⟩
                simpa [show pos.val + 1 + (t - (pos.val + 1)) = t by omega] using this
          simp only [Function.comp_apply] at hq
          rw [hpref_enc w hw pos, encodeWord_mem_encodeLang, hw_eq,
            show pos.val + 1 = ((List.ofFn uf).map some ++ [none]).length by simp,
            List.take_left] at hq
          exact ⟨List.ofFn uf, List.ofFn vf, hw_eq, hq⟩
        · rintro ⟨u, v, huv, hB⟩
          have hlen_uv : u.length + 1 + v.length = r := by
            have := congrArg List.length huv; simp at this; omega
          let pos : Fin r := ⟨u.length, by omega⟩
          refine ⟨pos, ?_⟩
          simp only [posBranch, Unbounded.eval_binCircuit_and, Bool.and_eq_true,
            Circuit.eval_mapOp (I := Unbounded.interpretation), Formula.eval_toCircuit,
            Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff,
            eval_unboundedDNF, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_wiring,
            unboundedOracleInterp_query, id_eq, Language.slice_eq_true_iff]
          refine ⟨fun j => ?_, ?_⟩
          · have hget := congrArg (fun l : List (Option α) => l[j.val]?) huv
            rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn] at hget
            split_ifs with hj
            · rw [decide_eq_true_eq]
              have hwj : w j = none := by
                have h2 : j.val = u.length := congrArg Fin.val hj
                rw [List.getElem?_eq_getElem (by simp; omega),
                  List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)] at hget
                simp only [List.length_map, h2, Nat.sub_self, List.getElem_singleton] at hget
                have hjeq : j = ⟨u.length, by omega⟩ := Fin.ext h2
                rw [hjeq]; exact Option.some.inj hget
              funext t; rw [hblock w hw j t _, hwj]
            · rw [decide_eq_true_eq]
              have hne : j.val ≠ u.length := fun h => hj (Fin.ext h)
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have hwj : w j = some (u[j.val]'hlt) := by
                  rw [List.getElem?_eq_getElem (by simp; omega),
                    List.getElem_append_left (by simp; omega),
                    List.getElem_append_left (by simp [hlt]), List.getElem_map] at hget
                  exact Option.some.inj hget
                exact ⟨u[j.val]'hlt, funext fun t => by rw [hblock w hw j t _, hwj]⟩
              · have hwj : w j = some (v[j.val - (u.length + 1)]'(by have := j.isLt; omega)) := by
                  rw [List.getElem?_eq_getElem (by simp; omega),
                    List.getElem_append_right (by simp; omega), List.getElem_map] at hget
                  simpa using Option.some.inj hget
                exact ⟨v[j.val - (u.length + 1)]'(by have := j.isLt; omega),
                  funext fun t => by rw [hblock w hw j t _, hwj]⟩
          · simp only [Function.comp_apply]
            rw [hpref_enc w hw pos, encodeWord_mem_encodeLang, huv,
              show pos.val + 1 = (u.map some ++ [none]).length by simp [pos], List.take_left]
            exact hB
      constructor
      · rintro ⟨hv, ho⟩
        obtain ⟨w, hw⟩ := hvalid.mp hv
        exact ⟨List.ofFn w, (hor w hw).mp ho, hw.symm⟩
      · rintro ⟨u, hu, huenc⟩
        have hulen : u.length = r := by
          have := congrArg List.length huenc
          simp only [encodeWord_length, List.length_ofFn, ← hmul] at this
          exact Nat.eq_of_mul_eq_mul_right Eopt.pos this
        let w : Fin r → Option α := fun i => u[i.val]'(by omega)
        have huw : List.ofFn w = u := List.ext_getElem (by simp [hulen]) fun t _ _ => by simp [w]
        have hw : List.ofFn x = encodeWord Eopt (List.ofFn w) := by rw [huw, huenc]
        exact ⟨hvalid.mpr ⟨w, hw⟩, (hor w hw).mpr (huw.symm ▸ hu)⟩
    · refine (Unbounded.depth_binCircuit_le _ rfl validC orC).trans ?_
      have hv : validC.depth ≤ 4 := by
        simp only [validC, Circuit.depth_mapOp]
        exact (Circuit.depth_comp_le _ _).trans
          (by rw [Circuit.depth_wiring]; exact depth_validEncodingCircuit_le Eopt r)
      have ho : orC.depth ≤ 6 := by
        refine (Circuit.depth_comp_le _ _).trans ?_
        rw [Circuit.depth_mapOp, Circuit.depth_oneGate]
        have hpi : (Circuit.pi posBranch).depth ≤ 5 := Circuit.depth_pi_le posBranch fun pos => by
          dsimp only [posBranch]
          refine (Unbounded.depth_binCircuit_le _ rfl _ _).trans ?_
          refine Nat.add_le_add_right (max_le ?_ ?_) 1
          · rw [Circuit.depth_mapOp]
            refine (Formula.depth_toCircuit_le _).trans ?_
            rw [Formula.depth]
            exact Nat.add_le_add_right (Finset.sup_le fun j _ => depth_unboundedDNF_le _ _) 1
          · exact (Circuit.depth_comp_le _ _).trans
              (by rw [Circuit.depth_oneGate, Circuit.depth_wiring]; decide)
        omega
      omega
    · rw [Unbounded.size_binCircuit]
      have hv : validC.size ≤ r * Kopt + 1 := by
        simp only [validC, Circuit.size_mapOp, Circuit.size_comp, Circuit.size_wiring, zero_add]
        exact size_validEncodingCircuit_le Eopt r
      have hpos_sz : ∀ pos : Fin r, (posBranch pos).size ≤ r * Kopt + 4 := by
        intro pos
        dsimp only [posBranch]
        rw [Unbounded.size_binCircuit]
        have hsum_chk : ∀ (f : Fin r → Formula Unbounded.signature len),
            (∀ j, (f j).size ≤ Kopt) →
            ((Formula.gate (σ := Unbounded.signature) (.and r) f).toCircuit.mapOp
              toUnboundedOracle).size ≤ r * Kopt + 1 := fun f hf => by
          rw [Circuit.size_mapOp, Formula.size_toCircuit, Formula.size]
          have hsum : ∑ j : Fin r, (f j).size ≤ r * Kopt := by
            calc _ ≤ ∑ _j : Fin r, Kopt := Finset.sum_le_sum fun j _ => hf j
              _ = r * Kopt := by simp
          exact Nat.add_le_add_right hsum 1
        have h2 : ∀ (sel : Fin ((pos.val + 1) * Eopt.width) → Fin len),
            ((Circuit.oneGate (σ := unboundedOracleSignature)
            (.query ((pos.val + 1) * Eopt.width)) id).comp
            (Circuit.wiring unboundedOracleSignature sel)).size = 1 := fun _ => by
          rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_wiring]
        exact (Nat.add_le_add_right (Nat.add_le_add (hsum_chk _ fun _ => size_unboundedDNF_le _ _)
          (h2 _).le) 1).trans (by omega)
      have ho : orC.size ≤ r * (r * Kopt + 4) + 1 := by
        simp only [orC, Circuit.size_comp, Circuit.size_mapOp, Circuit.size_oneGate,
          Circuit.size_pi]
        have hsum := Finset.sum_le_sum fun pos (_ : pos ∈ Finset.univ) => hpos_sz pos
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        exact Nat.add_le_add_right hsum 1
      have hle1 : r * Kopt ≤ len * Kopt := Nat.mul_le_mul_right Kopt hr_le
      have hle2 : r * (r * Kopt + 4) ≤ (len + 1) * (len * Kopt + 5) :=
        Nat.mul_le_mul (by omega) (by omega)
      dsimp only; omega
    · refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
      refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_pi fun pos => ?_)
      dsimp only [posBranch]
      refine oracleArityAtMost_comp (oracleArityAtMost_mapOp _ _)
        (oracleArityAtMost_append (oracleArityAtMost_mapOp _ _) ?_)
      refine oracleArityAtMost_comp ?_ ((oracleArityAtMost_iff _ _).mpr fun k => k.elim0)
      exact oracleArityAtMost_oneGate_query _ _ (by
        calc (pos.val + 1) * Eopt.width ≤ r * Eopt.width := Nat.mul_le_mul_right _ pos.isLt
          _ = len := hmul)
    · refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
      refine noOracleToOraclePath_comp_right (oracleFree_mapOp _)
        (noOracleToOraclePath_pi fun pos => ?_)
      dsimp only [posBranch]
      refine noOracleToOraclePath_binCircuit (.and 2) rfl (noOracleToOraclePath_mapOp _) ?_
      exact noOracleToOraclePath_comp_left (noOracleToOraclePath_oneGate_query _ _)
        (oracleFree_wiring _)
  · refine ⟨(Unbounded.constCircuit (Signature.Hom.id _) false).mapOp toUnboundedOracle,
      fun x => ?_,
      by rw [Circuit.depth_mapOp]; exact (Unbounded.depth_constCircuit_le _).trans (by decide),
      by rw [Circuit.size_mapOp, Unbounded.size_constCircuit]; dsimp only; omega,
      oracleArityAtMost_mapOp _ _, noOracleToOraclePath_mapOp _⟩
    funext o; rw [Subsingleton.elim o 0, single_apply,
      Circuit.eval_mapOp (I := Unbounded.interpretation), Unbounded.eval_constCircuit]
    symm; rw [Bool.eq_false_iff]; intro hmem
    rw [Language.slice_eq_true_iff] at hmem
    obtain ⟨w, ⟨u, v, rfl, _⟩, henc⟩ := hmem
    have hlen : (u.length + 1 + v.length) * Eopt.width = len := by
      have := congrArg List.length henc; simp [encodeWord_length] at this; linarith
    have hdvd : Eopt.width ∣ len := ⟨u.length + 1 + v.length, by rw [← hlen, Nat.mul_comm]⟩
    have hdiv_eq : len / Eopt.width = u.length + 1 + v.length := by
      rw [← hlen, Nat.mul_div_cancel _ Eopt.pos]
    exact hdiv ⟨hdvd, by omega⟩

/-- **Lemma `L to old`** (`longversion.tex:6083`): for every $\varphi_L(L)$-reachable $e \in O_L$
of a VPL $L$, $M_e \le_{\mathrm{cd}} \biguplus_{f \in O_L \text{ reachable}} L_f$. -/
theorem langMe_cdReduces_biUnion_langOfElem {α : Type} [Finite α] {V : VPAlphabet α}
    {L : Language α} (hvpl : IsVPL V L)
    (Eopt : AlphabetEncoding (Option α))
    (Esum : AlphabetEncoding
      ({ f : (syntacticExtAlgebra V L).O //
          IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) f } ⊕ Option α))
    {e : (syntacticExtAlgebra V L).O}
    (he_reach : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) e) :
    CDReduces Eopt Esum (langMe V L e)
      (disjointUnionLang fun f : { g : (syntacticExtAlgebra V L).O //
        IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) g } => langOfElem V L f.1)
          := by
  classical
  obtain ⟨_, hfinO⟩ := finite_syntacticR_of_isVPL hvpl
  let _ : Fintype (syntacticExtAlgebra V L).O := Fintype.ofFinite _
  let ReachO := { f : (syntacticExtAlgebra V L).O //
    IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) f }
  let _ : Fintype ReachO := Subtype.fintype _
  let B : Language (ReachO ⊕ Option α) := disjointUnionLang fun f : ReachO => langOfElem V L f.1
  let stabReach : Finset ReachO := Finset.univ.filter fun f => e * f.1 = e
  let prefLang (f : ReachO) : Language (Option α) :=
    { w | ∃ u v : List α,
        w = u.map some ++ [none] ++ v.map some ∧ u.map some ++ [none] ∈ langOfElem V L f.1 }
  have hMe_eq : langMe V L e =
      { w | ∃ f ∈ stabReach, w ∈ langOfElem V L f.1 } ⊓
      { w | ∀ f ∈ (Finset.univ : Finset ReachO), w ∈ (prefLang f)ᶜ } := by
    ext w
    change w ∈ langMe V L e ↔
      (∃ f ∈ stabReach, w ∈ langOfElem V L f.1) ∧
        ∀ f ∈ (Finset.univ : Finset ReachO), w ∉ prefLang f
    constructor
    · rintro ⟨c, rfl, hd, hstab⟩
      have hreach_c : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L)
          ((syntacticHom V L).toFunO c) :=
        IsReachableO.of_mul_left (hstab.symm ▸ he_reach)
      refine ⟨⟨⟨(syntacticHom V L).toFunO c, hreach_c⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstab⟩, ⟨c, rfl, rfl⟩⟩, fun f _ hpref => ?_⟩
      obtain ⟨u, v, huv, ⟨c', hc', _⟩⟩ := hpref
      obtain ⟨hu_eq, _⟩ := opt_split_inj huv.symm
      subst hu_eq
      have hsplit2 := opt_split_inj (u₁ := c.left) (v₁ := []) (u₂ := c'.left) (v₂ := c'.right)
        (by simpa using hc')
      have hc'L : c'.left = c.left := hsplit2.1.symm
      have hc'R : c'.right = [] := hsplit2.2.symm
      have hwm_L : WellMatched V c.left := by
        have := c'.wellMatched; rw [hc'L, hc'R, List.append_nil] at this; exact this
      rw [Context.delta_eq, hwm_L.heightDelta_eq_zero] at hd; omega
    · rintro ⟨⟨f, hf_stab, c, rfl, hfc⟩, hno_pref⟩
      have hstab : e * (syntacticHom V L).toFunO c = e := by
        rw [hfc]; exact (Finset.mem_filter.mp hf_stab).2
      have hpos : 0 < c.delta := by
        by_contra hle
        have hd0 : c.delta = 0 := le_antisymm (not_lt.mp hle) c.delta_nonneg
        have hwmL : WellMatched V c.left := by
          rw [wellMatched_iff_heightDelta]
          refine ⟨by rw [← Context.delta_eq]; exact hd0, fun p q hpq => ?_⟩
          exact c.wellMatched.prefix_heightDelta_nonneg p (q ++ c.right) (by rw [hpq,
            List.append_assoc])
        have hwmR : WellMatched V c.right := by
          have := c.wellMatched
          exact hwmL.of_append_left this
        let cL : Context V := Context.ofLeft ⟨c.left, hwmL⟩
        let cR : Context V := Context.ofRight ⟨c.right, hwmR⟩
        have hc_eq : c = cL * cR := by
          apply Context.ext <;> simp [cL, cR]
        have hreach_cL : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L)
            ((syntacticHom V L).toFunO cL) := by
          have h1 : (syntacticHom V L).toFunO cL * (syntacticHom V L).toFunO cR = f.1 := by
            rw [← map_mul, ← hc_eq, hfc]
          exact IsReachableO.of_mul_right (h1.symm ▸ f.2)
        exact hno_pref ⟨(syntacticHom V L).toFunO cL, hreach_cL⟩ (Finset.mem_univ _)
          ⟨c.left, c.right, rfl, ⟨cL, by simp [cL], rfl⟩⟩
      exact ⟨c, rfl, hpos, hstab⟩
  rw [hMe_eq]
  refine CDReduces.inter
    (CDReduces.biUnion_finset stabReach (fun f => langOfElem V L f.1) B fun f _ =>
      disjointUnionLang_cdReduces_inj Eopt Esum (fun g : ReachO => langOfElem V L g.1) f)
    (CDReduces.biInter_finset Finset.univ (fun f => (prefLang f)ᶜ) B fun f _ =>
      CDReduces.compl (CDReducesBool.trans (leftMarkedPrefix_cdReduces Eopt (langOfElem V L f.1))
        (disjointUnionLang_cdReduces_inj Eopt Esum (fun g : ReachO => langOfElem V L g.1) f)))


end Papers.arxiv_2302_13116
