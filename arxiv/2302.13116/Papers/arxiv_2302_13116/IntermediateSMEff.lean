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

public import Papers.arxiv_2302_13116.IntermediateSMBit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition `prop SM lowerbound`: Effective $\mathsf{SM}_{k, l} \le_{\mathrm{cd}} L$

This module completes Section 5.4.5 (`longversion.tex:6482–6757`) of *"The
$\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* Uniform constant-depth reduction $\mathsf{SM}_{A B', A' B} \le_{\mathrm{cd}} L_x$
  (`smLang_cdReduces_langOfElem`).
* Computable parameter synthesis `computeSMParams` and **Proposition `prop SM lowerbound`**
  (`prop_SM_lowerbound`).

## Main definitions

* `computeSMParams`

## Main results

* `smLang_cdReduces_langOfElem`
* `prop_SM_lowerbound`: Proposition `prop SM lowerbound` (`longversion.tex:6482`)
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Uniform constant-depth reduction $\mathsf{SM}_{A B', A' B} \le_{\mathrm{cd}} L_x$
(`longversion.tex:6634–6755`), working uniformly for all weakly length-synchronous witnesses
`(c₁, c₂)` of equal positive height delta and unequal length ratio. -/
theorem smLang_cdReduces_langOfElem {α : Type} [Finite α]
    {V : VPAlphabet α} {L : Language α}
    (Esm : AlphabetEncoding SMAlphabet) (Eopt : AlphabetEncoding (Option α))
    (hvpl : IsVPL V L) (hwls : IsWeaklyLengthSynchronousVPL V L)
    {x : (syntacticExtAlgebra V L).O}
    (hx_reach : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) x)
    (hx_idem : x * x = x) {c₁ c₂ : Context V}
    (hc₁ : (syntacticHom V L).toFunO c₁ = x) (hc₂ : (syntacticHom V L).toFunO c₂ = x)
    (hd₁ : 0 < c₁.delta) (hdeq : c₁.delta = c₂.delta)
    (hne_ratio : c₁.left.length * c₂.right.length ≠ c₂.left.length * c₁.right.length) :
    let A := 3 * c₁.left.length
    let A' := 2 * c₁.left.length + c₂.left.length
    let B := 3 * c₁.right.length
    let B' := 2 * c₁.right.length + c₂.right.length
    CDReduces Esm Eopt (smLang (A * B') (A' * B)) (langOfElem V L x) := by
  classical
  let u := c₁.left; let v := c₁.right
  let u' := c₂.left; let v' := c₂.right
  have hlen_pos : ∀ c : Context V, 0 < c.delta → 0 < c.left.length ∧ 0 < c.right.length := by
    intro c hd
    constructor
    · cases h : c.left with
      | nil =>
        rw [Context.delta_eq, h, WellMatched.nil.heightDelta_eq_zero] at hd; omega
      | cons _ _ => simp
    · cases h : c.right with
      | nil =>
        have h0 := c.wellMatched.heightDelta_eq_zero
        rw [h, List.append_nil, ← Context.delta_eq] at h0; omega
      | cons _ _ => simp
  have hu_pos : 0 < u.length := (hlen_pos c₁ hd₁).1
  have hv_pos : 0 < v.length := (hlen_pos c₁ hd₁).2
  have hd₂ : 0 < c₂.delta := hdeq ▸ hd₁
  have hu'_pos : 0 < u'.length := (hlen_pos c₂ hd₂).1
  have hv'_pos : 0 < v'.length := (hlen_pos c₂ hd₂).2
  let A := 3 * u.length
  let A' := 2 * u.length + u'.length
  let B := 3 * v.length
  let B' := 2 * v.length + v'.length
  let k := A * B'
  let l := A' * B
  have hk_pos : 0 < k := Nat.mul_pos (by dsimp only [A]; omega) (by dsimp only [B']; omega)
  have hl_pos : 0 < l := Nat.mul_pos (by dsimp only [A']; omega) (by dsimp only [B]; omega)
  have hkl_ne : k ≠ l := by
    intro heq; apply hne_ratio
    dsimp only [k, l, A, A', B, B'] at heq
    have : 3 * (u.length * v'.length) = 3 * (u'.length * v.length) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) this
  let M : ℕ := B * B'
  have hM_pos : 0 < M := Nat.mul_pos (by dsimp only [B]; omega) (by dsimp only [B']; omega)
  let c12 : Context V := ⟨u, v', wellMatched_cross_context hdeq⟩
  let c21 : Context V := ⟨u', v, wellMatched_cross_context hdeq.symm⟩
  obtain ⟨hdrop_21, hdrop_12⟩ :=
    greenJ_strict_drop_of_wls hvpl hwls hx_reach hx_idem hc₁ hc₂ hd₁ hdeq hne_ratio
  let c111 : Context V := c₁ * c₁ * c₁
  let c121 : Context V := c₁ * c₂ * c₁
  let cT : Context V := c111 ^ B'
  let cF : Context V := c121 ^ B
  let wL1 : List α := cT.left
  let wL2 : List α := cF.left
  let wR1 : List α := cT.right
  let wR2 : List α := cF.right
  have hpowL : ∀ (c : Context V) (m : ℕ), (c ^ m).left = listPow c.left m := by
    intro c m; induction m with
    | zero => simp [Context.one_left]
    | succ m ih => rw [pow_succ', Context.mul_left, ih, listPow_succ]
  have hpowR : ∀ (c : Context V) (m : ℕ), (c ^ m).right = listPow c.right m := by
    intro c m; induction m with
    | zero => simp [Context.one_right]
    | succ m ih => rw [pow_succ, Context.mul_right, ih, listPow_succ]
  have hpowD : ∀ (c : Context V) (m : ℕ), (c ^ m).delta = m * c.delta := by
    intro c m; induction m with
    | zero => simp [Context.delta_eq, WellMatched.nil.heightDelta_eq_zero]
    | succ m ih => rw [pow_succ, Context.delta_mul, ih]; push_cast; ring
  have hL1 : wL1.length = k := by
    simp only [wL1, cT, c111, hpowL, listPow_length, Context.mul_left, List.length_append, k, A]
    ring
  have hL2 : wL2.length = l := by
    simp only [wL2, cF, c121, hpowL, listPow_length, Context.mul_left, List.length_append, l, A']
    ring
  have hR1 : wR1.length = M := by
    simp only [wR1, cT, c111, hpowR, listPow_length, Context.mul_right, List.length_append, M, B]
    ring
  have hR2 : wR2.length = M := by
    simp only [wR2, cF, c121, hpowR, listPow_length, Context.mul_right, List.length_append, M, B']
    ring
  have hx_pow : ∀ m : ℕ, 0 < m → x ^ m = x := fun m hm => by
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m => rw [pow_succ, ih (Nat.succ_pos m), hx_idem]
  have hψT : (syntacticHom V L).toFunO cT = x := by
    have h1 : (syntacticHom V L).toFunO c111 = x := by simp [c111, map_mul, hc₁, hx_idem]
    rw [show cT = c111 ^ B' from rfl, map_pow, h1, hx_pow B' (by dsimp only [B']; omega)]
  have hψF : (syntacticHom V L).toFunO cF = x := by
    have h1 : (syntacticHom V L).toFunO c121 = x := by simp [c121, map_mul, hc₁, hc₂, hx_idem]
    rw [show cF = c121 ^ B from rfl, map_pow, h1, hx_pow B (by dsimp only [B]; omega)]
  let validSM : Language SMAlphabet :=
    { w | ∃ xs ys : List Bool,
        w = xs.flatMap (fun b => if b then smLeftBlock k else smLeftBlock l) ++
          ys.map (fun b => if b then SMAlphabet.b1 else SMAlphabet.b2) }
  let smMapLang : Language SMAlphabet :=
    { w | ∃ xs ys : List Bool,
        w = xs.flatMap (fun b => if b then smLeftBlock k else smLeftBlock l) ++
          ys.map (fun b => if b then SMAlphabet.b1 else SMAlphabet.b2) ∧
        xs ≠ [] ∧
        (xs.flatMap fun b => if b then wL1 else wL2).map some ++ [none] ++
          (ys.flatMap fun b => if b then wR1 else wR2).map some ∈ langOfElem V L x }
  let smMapLangDet : Language SMAlphabet :=
    Papers.arxiv_2302_13116.smMapLangDet Eopt wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos
      (langOfElem V L x)
  -- Step 1: `smLang k l = { [] } ⊔ (validSM ⊓ smMapLang)`.
  have hsem : smLang k l = ({ [] } : Language SMAlphabet) ⊔ (validSM ⊓ smMapLang) := by
    ext w
    change w ∈ smLang k l ↔ w = [] ∨ w ∈ validSM ∧ w ∈ smMapLang
    rw [smLang_mem_iff]
    constructor
    · rintro ⟨bs, rfl⟩
      cases bs with
      | nil => left; rfl
      | cons b₀ bs' =>
        right
        refine ⟨⟨b₀ :: bs', (b₀ :: bs').reverse, rfl⟩,
          b₀ :: bs', (b₀ :: bs').reverse, rfl, List.cons_ne_nil _ _, ?_⟩
        have hprod : ∀ (l' : List Bool), l' ≠ [] →
            let C : Context V := (l'.map fun b => if b then cT else cF).prod
            C.left = l'.flatMap (fun b => if b then wL1 else wL2) ∧
            C.right = l'.reverse.flatMap (fun b => if b then wR1 else wR2) ∧
            (syntacticHom V L).toFunO C = x := by
          intro l'
          induction l' with
          | nil => intro h; exact absurd rfl h
          | cons b rest ih =>
            intro _
            cases rest with
            | nil => cases b <;> simp [wL1, wL2, wR1, wR2, hψT, hψF]
            | cons b' rest' =>
              obtain ⟨ihL, ihR, ihψ⟩ := ih (List.cons_ne_nil _ _)
              refine ⟨?_, ?_, ?_⟩
              · rw [List.map_cons, List.prod_cons, Context.mul_left, ihL, List.flatMap_cons]
                cases b <;> rfl
              · rw [List.map_cons, List.prod_cons, Context.mul_right, ihR, List.reverse_cons,
                  List.flatMap_append, List.flatMap_singleton]
                cases b <;> simp [wR1, wR2]
              · rw [List.map_cons, List.prod_cons, map_mul, ihψ]
                cases b <;> simp [hψT, hψF, hx_idem]
        obtain ⟨hCL, hCR, hCψ⟩ := hprod (b₀ :: bs') (List.cons_ne_nil _ _)
        exact ⟨((b₀ :: bs').map fun b => if b then cT else cF).prod,
          by rw [hCL, hCR], hCψ⟩
    · rintro (rfl | ⟨_, xs, ys, rfl, hxs_ne, ⟨c, hc_eq, hcψ⟩⟩)
      · exact ⟨[], rfl⟩
      · have hlen_l : (xs.flatMap fun b => if b then wL1 else wL2).length = c.left.length := by
          by_contra hne
          let uX := xs.flatMap fun b => if b then wL1 else wL2
          let vY := ys.flatMap fun b => if b then wR1 else wR2
          have hc' : uX.map some ++ [none] ++ vY.map some =
              c.left.map some ++ [none] ++ c.right.map some := hc_eq
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hg := congrArg (fun z => z[uX.length]?) hc'
            rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_map,
              Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, List.append_assoc,
              List.getElem?_append_left (by rw [List.length_map]; exact hlt), List.getElem?_map,
              List.getElem?_eq_getElem hlt] at hg
            cases hg
          · have hg := congrArg (fun z => z[c.left.length]?) hc'
            rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_map]; exact hgt),
              List.getElem?_map, List.getElem?_eq_getElem hgt, List.append_assoc,
              List.getElem?_append_right (by simp), List.length_map, Nat.sub_self,
              List.singleton_append, List.getElem?_cons_zero] at hg
            cases hg
        rw [List.append_assoc, List.append_assoc] at hc_eq
        have ⟨hL_map, hR_cons⟩ := List.append_inj hc_eq (by simp [hlen_l])
        have hcL : c.left = xs.flatMap fun b => if b then wL1 else wL2 :=
          (List.map_injective_iff.mpr (Option.some_injective α) hL_map).symm
        have hcR : c.right = ys.flatMap fun b => if b then wR1 else wR2 :=
          (List.map_injective_iff.mpr (Option.some_injective α) (List.cons.inj hR_cons).2).symm
        have hpref_u : ∀ p q, u = p ++ q → 0 ≤ heightDelta V p := fun p q hpq =>
          c₁.wellMatched.prefix_heightDelta_nonneg p (q ++ v)
            (by dsimp only [u, v] at hpq ⊢; rw [hpq, List.append_assoc])
        have hpref_u' : ∀ p q, u' = p ++ q → 0 ≤ heightDelta V p := fun p q hpq =>
          c₂.wellMatched.prefix_heightDelta_nonneg p (q ++ v')
            (by dsimp only [u', v'] at hpq ⊢; rw [hpq, List.append_assoc])
        have hsuf_v : ∀ p q, v = p ++ q → heightDelta V q ≤ 0 := fun p q hpq => by
          have hnn := c₁.wellMatched.prefix_heightDelta_nonneg (u ++ p) q
            (by dsimp only [u, v] at hpq ⊢; rw [List.append_assoc, ← hpq])
          have h0 := c₁.wellMatched.heightDelta_eq_zero
          dsimp only [u, v] at hpq hnn
          rw [hpq, ← List.append_assoc, heightDelta_append] at h0; omega
        have hsuf_v' : ∀ p q, v' = p ++ q → heightDelta V q ≤ 0 := fun p q hpq => by
          have hnn := c₂.wellMatched.prefix_heightDelta_nonneg (u' ++ p) q
            (by dsimp only [u', v'] at hpq ⊢; rw [List.append_assoc, ← hpq])
          have h0 := c₂.wellMatched.heightDelta_eq_zero
          dsimp only [u', v'] at hpq hnn
          rw [hpq, ← List.append_assoc, heightDelta_append] at h0; omega
        have hpref_app : ∀ {s₁ s₂ : List α},
            (∀ p q, s₁ = p ++ q → 0 ≤ heightDelta V p) →
            (∀ p q, s₂ = p ++ q → 0 ≤ heightDelta V p) →
            ∀ p q, s₁ ++ s₂ = p ++ q → 0 ≤ heightDelta V p := by
          intro s₁ s₂ h₁ h₂ p q hpq
          rcases List.append_eq_append_iff.mp hpq with ⟨r, rfl, h2⟩ | ⟨r, h1, _⟩
          · rw [heightDelta_append]
            have := h₁ s₁ [] (by simp); have := h₂ r q h2; omega
          · exact h₁ p r h1
        have hsuf_app : ∀ {s₁ s₂ : List α},
            (∀ p q, s₁ = p ++ q → heightDelta V q ≤ 0) →
            (∀ p q, s₂ = p ++ q → heightDelta V q ≤ 0) →
            ∀ p q, s₁ ++ s₂ = p ++ q → heightDelta V q ≤ 0 := by
          intro s₁ s₂ h₁ h₂ p q hpq
          rcases List.append_eq_append_iff.mp hpq with ⟨r, _, h2⟩ | ⟨r, h1, rfl⟩
          · exact h₂ r q h2
          · rw [heightDelta_append]
            have := h₁ p r h1; have := h₂ [] s₂ rfl; omega
        have hpref_pow : ∀ {s : List α}, (∀ p q, s = p ++ q → 0 ≤ heightDelta V p) →
            ∀ m p q, listPow s m = p ++ q → 0 ≤ heightDelta V p := by
          intro s hs m; induction m with
          | zero =>
            intro p q hpq
            rw [listPow_zero] at hpq
            cases p with
            | nil => simp [WellMatched.nil.heightDelta_eq_zero]
            | cons _ _ => cases hpq
          | succ m ih => intro p q hpq; rw [listPow_succ] at hpq; exact hpref_app hs ih p q hpq
        have hsuf_pow : ∀ {s : List α}, (∀ p q, s = p ++ q → heightDelta V q ≤ 0) →
            ∀ m p q, listPow s m = p ++ q → heightDelta V q ≤ 0 := by
          intro s hs m; induction m with
          | zero =>
            intro p q hpq
            rw [listPow_zero] at hpq
            cases q with
            | nil => simp [WellMatched.nil.heightDelta_eq_zero]
            | cons _ _ => simp at hpq
          | succ m ih => intro p q hpq; rw [listPow_succ] at hpq; exact hsuf_app hs ih p q hpq
        have hpref_wL : ∀ (b : Bool) p q, (if b then wL1 else wL2) = p ++ q →
            0 ≤ heightDelta V p := by
          intro b; cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, wL2, cF, c121, hpowL, Context.mul_left]
            exact hpref_pow (hpref_app (hpref_app hpref_u hpref_u') hpref_u) B
          · simp only [↓reduceIte, wL1, cT, c111, hpowL, Context.mul_left]
            exact hpref_pow (hpref_app (hpref_app hpref_u hpref_u) hpref_u) B'
        have hsuf_wR : ∀ (b : Bool) p q, (if b then wR1 else wR2) = p ++ q →
            heightDelta V q ≤ 0 := by
          intro b; cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, wR2, cF, c121, hpowR, Context.mul_right]
            exact hsuf_pow (hsuf_app hsuf_v (hsuf_app hsuf_v' hsuf_v)) B
          · simp only [↓reduceIte, wR1, cT, c111, hpowR, Context.mul_right]
            exact hsuf_pow (hsuf_app hsuf_v (hsuf_app hsuf_v hsuf_v)) B'
        have hpref_flat : ∀ (l' : List Bool) p q,
            (l'.flatMap fun b => if b then wL1 else wL2) = p ++ q →
            0 ≤ heightDelta V p := by
          intro l'; induction l' with
          | nil =>
            intro p q hpq
            cases p with
            | nil => simp [WellMatched.nil.heightDelta_eq_zero]
            | cons _ _ => simp at hpq
          | cons b t ih =>
            intro p q hpq; rw [List.flatMap_cons] at hpq; exact hpref_app (hpref_wL b) ih p q hpq
        have hsuf_flat : ∀ (l' : List Bool) p q,
            (l'.flatMap fun b => if b then wR1 else wR2) = p ++ q →
            heightDelta V q ≤ 0 := by
          intro l'; induction l' with
          | nil =>
            intro p q hpq
            cases q with
            | nil => simp [WellMatched.nil.heightDelta_eq_zero]
            | cons _ _ => simp at hpq
          | cons b t ih =>
            intro p q hpq; rw [List.flatMap_cons] at hpq; exact hsuf_app (hsuf_wR b) ih p q hpq
        have hwm_of_pref_suf : ∀ {x' y' : List α},
            heightDelta V (x' ++ y') = 0 →
            (∀ p q, x' = p ++ q → 0 ≤ heightDelta V p) →
            (∀ p q, y' = p ++ q → heightDelta V q ≤ 0) →
            WellMatched V (x' ++ y') := by
          intro x' y' h0 hpx hsy
          rw [wellMatched_iff_heightDelta]
          refine ⟨h0, fun p q hpq => ?_⟩
          rcases List.append_eq_append_iff.mp hpq with ⟨r, rfl, hy'⟩ | ⟨r, hx', _⟩
          · have h1 := hsy r q hy'
            rw [hy', ← List.append_assoc, heightDelta_append] at h0; omega
          · exact hpx p r hx'
        have hd_wL_pos : ∀ (b : Bool), 0 < heightDelta V (if b then wL1 else wL2) := by
          intro b; cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, wL2, ← Context.delta_eq, cF, c121,
              hpowD, Context.delta_mul]
            have hBpos : (0 : ℤ) < B := by dsimp only [B]; omega
            nlinarith
          · simp only [↓reduceIte, wL1, ← Context.delta_eq, cT, c111, hpowD, Context.delta_mul]
            have hB'pos : (0 : ℤ) < B' := by dsimp only [B']; omega
            nlinarith
        have hd_wR_neg : ∀ (b : Bool), heightDelta V (if b then wR1 else wR2) < 0 := by
          intro b
          have h0 : heightDelta V (if b then wL1 else wL2) +
              heightDelta V (if b then wR1 else wR2) = 0 := by
            cases b
            · simpa [wL2, wR2, heightDelta_append] using cF.wellMatched.heightDelta_eq_zero
            · simpa [wL1, wR1, heightDelta_append] using cT.wellMatched.heightDelta_eq_zero
          have := hd_wL_pos b; omega
        have hys_eq : ys = xs.reverse := by
          suffices hstrip : ∀ (xs' ys' : List Bool) (C : Context V),
              C.left = xs'.flatMap (fun b => if b then wL1 else wL2) →
              C.right = ys'.reverse.flatMap (fun b => if b then wR1 else wR2) →
              GreenJLe x ((syntacticHom V L).toFunO C) →
              ys' = xs' by
            have := hstrip xs ys.reverse c hcL (by simpa using hcR) ⟨1, 1, by simp [hcψ]⟩
            simpa using congrArg List.reverse this
          intro xs'
          induction xs' with
          | nil =>
            intro ys' C hCL hCR _
            cases ys' with
            | nil => rfl
            | cons b' ys'' =>
              exfalso
              have h0 := C.wellMatched.heightDelta_eq_zero
              rw [heightDelta_append, hCL, hCR, List.flatMap_nil,
                WellMatched.nil.heightDelta_eq_zero, zero_add, List.reverse_cons,
                List.flatMap_append, List.flatMap_singleton, heightDelta_append] at h0
              have h1 := hd_wR_neg b'
              have h2 : heightDelta V (ys''.reverse.flatMap fun b => if b then wR1 else wR2) ≤ 0 :=
                hsuf_flat _ [] _ rfl
              omega
          | cons b xs'' ih =>
            intro ys' C hCL hCR hJle
            cases ys' with
            | nil =>
              exfalso
              have h0 := C.wellMatched.heightDelta_eq_zero
              rw [heightDelta_append, hCL, hCR, List.flatMap_cons, List.reverse_nil,
                List.flatMap_nil, WellMatched.nil.heightDelta_eq_zero, add_zero,
                heightDelta_append] at h0
              have h1 := hd_wL_pos b
              have h2 : 0 ≤ heightDelta V (xs''.flatMap fun b => if b then wL1 else wL2) :=
                hpref_flat xs'' _ [] (List.append_nil _).symm
              omega
            | cons b' ys'' =>
              by_cases hbb : b = b'
              · subst hbb
                let cB : Context V := if b then cT else cF
                let xRem := xs''.flatMap fun b => if b then wL1 else wL2
                let yRem := ys''.reverse.flatMap fun b => if b then wR1 else wR2
                have h0_rem : heightDelta V (xRem ++ yRem) = 0 := by
                  have h0C := C.wellMatched.heightDelta_eq_zero
                  have h0B := cB.wellMatched.heightDelta_eq_zero
                  rw [heightDelta_append, hCL, hCR, List.flatMap_cons, List.reverse_cons,
                    List.flatMap_append, List.flatMap_singleton, heightDelta_append,
                    heightDelta_append] at h0C
                  rw [heightDelta_append] at h0B
                  have hcBL : cB.left = (if b then wL1 else wL2) := by cases b <;> rfl
                  have hcBR : cB.right = (if b then wR1 else wR2) := by cases b <;> rfl
                  rw [hcBL, hcBR] at h0B
                  rw [heightDelta_append]; dsimp only [xRem, yRem]; omega
                let C' : Context V := ⟨xRem, yRem,
                  hwm_of_pref_suf h0_rem (hpref_flat xs'') (hsuf_flat ys''.reverse)⟩
                have hCeq : C = cB * C' := Context.ext
                  (by rw [hCL, List.flatMap_cons, Context.mul_left]; cases b <;> rfl)
                  (by rw [hCR, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
                      Context.mul_right]; cases b <;> rfl)
                have hJ' : GreenJLe x ((syntacticHom V L).toFunO C') := by
                  obtain ⟨g₁, g₂, hg⟩ := hJle
                  rw [hCeq, map_mul] at hg
                  exact ⟨g₁ * (syntacticHom V L).toFunO cB, g₂, by simpa [mul_assoc] using hg⟩
                exact congrArg (b :: ·) (ih ys'' C' rfl rfl hJ')
              · exfalso
                cases b <;> cases b'
                · exact hbb rfl
                · have hBpos : 1 ≤ B := by dsimp only [B]; omega
                  have hB'pos : 1 ≤ B' := by dsimp only [B']; omega
                  let cBad : Context V := c₁ * c21 * c₁
                  let xTilde := listPow c121.left (B - 1) ++
                    xs''.flatMap fun b => if b then wL1 else wL2
                  let yTilde := (ys''.reverse.flatMap fun b => if b then wR1 else wR2) ++
                    listPow c111.right (B' - 1)
                  have hCL' : C.left = cBad.left ++ xTilde := by
                    have hBadL : cBad.left = c121.left := by
                      simp [cBad, c121, c21, u', Context.mul_left]
                    have hwL2_eq : wL2 = cBad.left ++ listPow c121.left (B - 1) := by
                      have hBeq : B = (B - 1) + 1 := by omega
                      change cF.left = _
                      conv_lhs => rw [show cF = c121 ^ B from rfl, hpowL, hBeq, listPow_succ]
                      rw [hBadL]
                    rw [hCL, List.flatMap_cons]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    nth_rw 1 [hwL2_eq]
                    rw [List.append_assoc]
                  have hCR' : C.right = yTilde ++ cBad.right := by
                    have hBadR : cBad.right = c111.right := by
                      simp [cBad, c111, c21, v, Context.mul_right]
                    have hwR1_eq : wR1 = listPow c111.right (B' - 1) ++ cBad.right := by
                      have hB'eq : B' = (B' - 1) + 1 := by omega
                      change cT.right = _
                      conv_lhs => rw [show cT = c111 ^ B' from rfl, hpowR, hB'eq, listPow_succ']
                      rw [hBadR]
                    calc C.right =
                      (ys''.reverse.flatMap fun b => if b then wR1 else wR2) ++ wR1 := by
                          rw [hCR, List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
                          simp only [↓reduceIte]
                      _ = (ys''.reverse.flatMap fun b => if b then wR1 else wR2) ++
                            (listPow c111.right (B' - 1) ++ cBad.right) := congrArg (_ ++ ·) hwR1_eq
                      _ = yTilde ++ cBad.right := (List.append_assoc _ _ _).symm
                  have h0_t : heightDelta V (xTilde ++ yTilde) = 0 := by
                    have h0C : heightDelta V (C.left ++ C.right) = 0 :=
                      C.wellMatched.heightDelta_eq_zero
                    have h0B : heightDelta V (cBad.left ++ cBad.right) = 0 :=
                      cBad.wellMatched.heightDelta_eq_zero
                    have h1 := heightDelta_append V cBad.left xTilde
                    have h2 := heightDelta_append V yTilde cBad.right
                    rw [heightDelta_append, hCL', hCR', h1, h2] at h0C
                    rw [heightDelta_append] at h0B
                    rw [heightDelta_append]; linarith
                  have hwm_t : WellMatched V (xTilde ++ yTilde) :=
                    hwm_of_pref_suf h0_t
                      (hpref_app (hpref_pow (hpref_app (hpref_app hpref_u hpref_u') hpref_u) _)
                        (hpref_flat xs''))
                      (hsuf_app (hsuf_flat ys''.reverse)
                        (hsuf_pow (hsuf_app hsuf_v (hsuf_app hsuf_v hsuf_v)) _))
                  let Ctilde : Context V := ⟨xTilde, yTilde, hwm_t⟩
                  have hCeq : C = cBad * Ctilde := Context.ext hCL' hCR'
                  apply hdrop_21
                  refine ⟨⟨1, (syntacticHom V L).toFunO c21 * x, ?_⟩, ?_⟩
                  · dsimp only [c21, u', v]; simp [map_mul, hc₁, mul_assoc]
                  · obtain ⟨g₁, g₂, hg⟩ := hJle
                    rw [hCeq, map_mul] at hg
                    exact ⟨g₁, (syntacticHom V L).toFunO Ctilde * g₂,
                      by simpa [cBad, mul_assoc] using hg⟩
                · have hBpos : 1 ≤ B := by dsimp only [B]; omega
                  have hB'pos : 1 ≤ B' := by dsimp only [B']; omega
                  let cBad : Context V := c₁ * c12 * c₁
                  let xTilde := listPow c111.left (B' - 1) ++
                    xs''.flatMap fun b => if b then wL1 else wL2
                  let yTilde := (ys''.reverse.flatMap fun b => if b then wR1 else wR2) ++
                    listPow c121.right (B - 1)
                  have hCL' : C.left = cBad.left ++ xTilde := by
                    have hBadL : cBad.left = c111.left := by
                      simp [cBad, c111, c12, u, Context.mul_left]
                    have hwL1_eq : wL1 = cBad.left ++ listPow c111.left (B' - 1) := by
                      have hB'eq : B' = (B' - 1) + 1 := by omega
                      change cT.left = _
                      conv_lhs => rw [show cT = c111 ^ B' from rfl, hpowL, hB'eq, listPow_succ]
                      rw [hBadL]
                    rw [hCL, List.flatMap_cons]
                    simp only [↓reduceIte]
                    nth_rw 1 [hwL1_eq]
                    rw [List.append_assoc]
                  have hCR' : C.right = yTilde ++ cBad.right := by
                    have hBadR : cBad.right = c121.right := by
                      simp [cBad, c121, c12, v', Context.mul_right]
                    have hwR2_eq : wR2 = listPow c121.right (B - 1) ++ cBad.right := by
                      have hBeq : B = (B - 1) + 1 := by omega
                      change cF.right = _
                      conv_lhs => rw [show cF = c121 ^ B from rfl, hpowR, hBeq, listPow_succ']
                      rw [hBadR]
                    calc C.right =
                      (ys''.reverse.flatMap fun b => if b then wR1 else wR2) ++ wR2 := by
                          rw [hCR, List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
                          simp only [Bool.false_eq_true, ↓reduceIte]
                      _ = (ys''.reverse.flatMap fun b => if b then wR1 else wR2) ++
                            (listPow c121.right (B - 1) ++ cBad.right) := congrArg (_ ++ ·) hwR2_eq
                      _ = yTilde ++ cBad.right := (List.append_assoc _ _ _).symm
                  have h0_t : heightDelta V (xTilde ++ yTilde) = 0 := by
                    have h0C : heightDelta V (C.left ++ C.right) = 0 :=
                      C.wellMatched.heightDelta_eq_zero
                    have h0B : heightDelta V (cBad.left ++ cBad.right) = 0 :=
                      cBad.wellMatched.heightDelta_eq_zero
                    have h1 := heightDelta_append V cBad.left xTilde
                    have h2 := heightDelta_append V yTilde cBad.right
                    rw [heightDelta_append, hCL', hCR', h1, h2] at h0C
                    rw [heightDelta_append] at h0B
                    rw [heightDelta_append]; linarith
                  have hwm_t : WellMatched V (xTilde ++ yTilde) :=
                    hwm_of_pref_suf h0_t
                      (hpref_app (hpref_pow (hpref_app (hpref_app hpref_u hpref_u) hpref_u) _)
                        (hpref_flat xs''))
                      (hsuf_app (hsuf_flat ys''.reverse)
                        (hsuf_pow (hsuf_app hsuf_v (hsuf_app hsuf_v' hsuf_v)) _))
                  let Ctilde : Context V := ⟨xTilde, yTilde, hwm_t⟩
                  have hCeq : C = cBad * Ctilde := Context.ext hCL' hCR'
                  apply hdrop_12
                  refine ⟨⟨1, (syntacticHom V L).toFunO c12 * x, ?_⟩, ?_⟩
                  · dsimp only [c12, u, v']; simp [map_mul, hc₁, mul_assoc]
                  · obtain ⟨g₁, g₂, hg⟩ := hJle
                    rw [hCeq, map_mul] at hg
                    exact ⟨g₁, (syntacticHom V L).toFunO Ctilde * g₂,
                      by simpa [cBad, mul_assoc] using hg⟩
                · exact hbb rfl
        exact ⟨xs, by rw [hys_eq, smPairWord_eq]⟩
  -- Step 2: `validSM ⊓ smMapLang = validSM ⊓ smMapLangDet`.
  have hdet_eq : validSM ⊓ smMapLang = validSM ⊓ smMapLangDet := by
    ext w
    simp only [Language.mem_inf]
    refine and_congr_right fun hwV => ?_
    obtain ⟨xs, ys, rfl⟩ := hwV
    let uS := xs.flatMap fun b => if b then smLeftBlock k else smLeftBlock l
    let vS := ys.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2
    have huS_ac : ∀ z ∈ uS, z = .a ∨ z = .c := by
      intro z hz
      obtain ⟨b, _, hzb⟩ := List.mem_flatMap.mp hz
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, smLeftBlock_eq, List.mem_cons,
        List.mem_replicate] at hzb
      · rcases hzb with rfl | ⟨_, rfl⟩ <;> simp
      · rcases hzb with rfl | ⟨_, rfl⟩ <;> simp
    have hvS_b : ∀ z ∈ vS, z = .b1 ∨ z = .b2 := by
      intro z hz; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz; cases b <;> simp
    have hsplit_uniq : ∀ (p : ℕ), p ≤ (uS ++ vS).length →
        (∀ j : Fin (uS ++ vS).length,
          if j.val < p then (uS ++ vS)[j] = .a ∨ (uS ++ vS)[j] = .c
          else (uS ++ vS)[j] = .b1 ∨ (uS ++ vS)[j] = .b2) →
        p = uS.length := by
      intro p hpr hsp
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hsp ⟨p, by simp; omega⟩
        simp only [lt_irrefl, ↓reduceIte, Fin.getElem_fin, List.getElem_append_left hlt] at h1
        have h2 := huS_ac _ (List.getElem_mem hlt)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> cases h2
      · have hv_pos' : 0 < vS.length := by simp only [List.length_append] at hpr; omega
        have h1 := hsp ⟨uS.length, by simp only [List.length_append]; omega⟩
        simp only [hgt, ↓reduceIte, Fin.getElem_fin, List.getElem_append_right le_rfl,
          Nat.sub_self] at h1
        have h2 := hvS_b _ (List.getElem_mem hv_pos')
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> cases h2
    have hbits_eq : ∀ (hxs : xs ≠ []),
        let hpr : uS.length ≤ (uS ++ vS).length := by simp
        List.ofFn (smMapOutBitBool Eopt k l wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos
          (uS ++ vS) uS.length hpr) =
        encodeWord Eopt ((xs.flatMap fun b => if b then wL1 else wL2).map some ++ [none] ++
          (ys.flatMap fun b => if b then wR1 else wR2).map some) := by
      intro hxs
      let u' := xs.flatMap fun b => if b then wL1 else wL2
      let v' := ys.flatMap fun b => if b then wR1 else wR2
      let Z : List (Option α) := u'.map some ++ [none] ++ v'.map some
      have hu'_len : u'.length = uS.length := by
        dsimp only [u', uS]
        have hmap : ∀ l' : List Bool,
            (l'.flatMap fun b => if b then wL1 else wL2).length =
            (l'.flatMap fun b => if b then smLeftBlock k else smLeftBlock l).length := by
          intro l'; induction l' with
          | nil => rfl
          | cons b rest ih =>
            simp only [List.flatMap_cons, List.length_append, ih]
            cases b <;> simp [hL1, hL2, smLeftBlock_length hk_pos, smLeftBlock_length hl_pos]
        exact hmap xs
      have hv'_len : v'.length = ys.length * M := by
        dsimp only [v']
        have hmap : ∀ l' : List Bool,
            (l'.flatMap fun b => if b then wR1 else wR2).length = l'.length * M := by
          intro l'; induction l' with
          | nil => simp
          | cons b rest ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, ih]
            cases b <;> simp [hR1, hR2, Nat.add_comm]
        exact hmap ys
      have hZ_len : Z.length = uS.length + 1 + ((uS ++ vS).length - uS.length) * M := by
        simp only [Z, List.length_append, List.length_map, List.length_singleton, hu'_len, hv'_len,
          vS, Nat.add_sub_cancel_left]
      refine List.ext_getElem (by rw [List.length_ofFn, encodeWord_length, hZ_len])
        fun t ht₁ ht₂ => ?_
      simp only [List.length_ofFn] at ht₁
      rw [List.getElem_ofFn]
      let q : ℕ := t / Eopt.width
      let b : Fin Eopt.width := ⟨t % Eopt.width, Nat.mod_lt t Eopt.pos⟩
      have hq_lt : q < Z.length := by
        rw [hZ_len]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht₁)
      have ht_eq : q * Eopt.width + b.val = t := by
        simpa [q, b, Nat.mul_comm] using Nat.div_add_mod t Eopt.width
      have hZ_ofFn : Z = List.ofFn (fun j : Fin Z.length => Z[j.val]) :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      have hget_enc : (encodeWord Eopt Z)[t]'ht₂ = Eopt.encode Z[q] b := by
        have hg := encodeWord_ofFn_getElem Eopt (fun j : Fin Z.length => Z[j.val])
          ⟨q, hq_lt⟩ b (by rw [encodeWord_length, List.length_ofFn, ht_eq, hZ_len]; exact ht₁)
        simpa [hZ_ofFn.symm, ht_eq] using hg
      rw [hget_enc]
      by_cases hq1 : q < uS.length
      · -- `q < uS.length`: use `smBlock_cover` and `smBlock_cover_unique`!
        rw [smMapOutBitBool_lt (hq1 := hq1)]
        dsimp only
        obtain ⟨_, flag, off, hoff, hle1, hle2, ha, hc, hend, hget⟩ :=
          smBlock_cover hk_pos hl_pos hkl_ne hL1 hL2 xs q hq1
        have hZq : Z[q] = some ((if flag then wL1 else wL2)[off]'(by
            cases flag <;> simp [hL1, hL2] at hoff ⊢ <;> omega)) := by
          dsimp only [Z]
          rw [List.getElem_append_left (by simp [hu'_len]; omega),
            List.getElem_append_left (by simp [hu'_len]; omega),
            List.getElem_map]
          exact congrArg some hget
        rw [hZq, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        have hok_iff : ∀ (fl : Bool) (len : ℕ) (hfl : len = if fl then k else l)
            (wL : List α) (hwL : wL = if fl then wL1 else wL2) (hlen : wL.length = len)
            (o : Fin len),
            (if hle : o.val ≤ q ∧ q - o.val + len ≤ uS.length then
              decide ((uS ++ vS)[q - o.val]'(by simp; omega) = .a) &&
              decide (∀ s : Fin (len - 1),
                (uS ++ vS)[q - o.val + 1 + s.val]'(by simp; omega) = .c) &&
              (if hltp : q - o.val + len < uS.length then
                decide ((uS ++ vS)[q - o.val + len]'(by simp; omega) = .a) else true) &&
              Eopt.encode (some (wL[o.val]'(by omega))) b
            else false) = true ↔
            fl = flag ∧ o.val = off ∧
              Eopt.encode (some ((if flag then wL1 else wL2)[off]'(by
                cases flag <;> simp [hL1, hL2] at hoff ⊢ <;> omega))) b = true := by
          intro fl len hfl wL hwL hlen o
          constructor
          · intro htrue
            by_cases hle : o.val ≤ q ∧ q - o.val + len ≤ uS.length
            · simp only [hle, and_self, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at htrue
              obtain ⟨⟨⟨hA, hC⟩, hE⟩, hB⟩ := htrue
              rw [List.getElem_append_left (by omega)] at hA
              have hC' : ∀ s, (hs : s < (if fl then k else l) - 1) →
                  uS[q - o.val + 1 + s]'(by omega) = .c := by
                intro s hs
                have h1 := hC ⟨s, by omega⟩
                rwa [List.getElem_append_left (by omega)] at h1
              have hE' : q - o.val + (if fl then k else l) = uS.length ∨
                  ∃ h : q - o.val + (if fl then k else l) < uS.length,
                    uS[q - o.val + (if fl then k else l)]'h = .a := by
                by_cases hltp : q - o.val + len < uS.length
                · right
                  simp only [hltp, ↓reduceDIte, decide_eq_true_eq,
                    List.getElem_append_left hltp] at hE
                  exact ⟨by omega, by simpa [← hfl] using hE⟩
                · left; omega
              obtain ⟨rfl, ho_eq⟩ := smBlock_cover_unique hk_pos hl_pos hkl_ne uS q fl flag
                o.val off (by omega) hoff hle.1 hle1 (by omega) hle2 hA ha hC' hc hE' hend
              refine ⟨rfl, ho_eq, ?_⟩
              subst hwL; simpa [ho_eq] using hB
            · simp only [hle, ↓reduceDIte, Bool.false_eq_true] at htrue
          · rintro ⟨rfl, ho_eq, hB⟩
            have ho_val : o.val = off := ho_eq
            have hle2' : q - off + len ≤ uS.length := by rw [hfl]; exact hle2
            have hle : o.val ≤ q ∧ q - o.val + len ≤ uS.length := by omega
            simp only [hle, and_self, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · rw [List.getElem_append_left (by omega)]; simpa [ho_eq] using ha
            · intro s
              rw [List.getElem_append_left (by omega)]
              simpa [ho_eq] using hc s.val (by omega)
            · by_cases hltp : q - o.val + len < uS.length
              · simp only [hltp, ↓reduceDIte, decide_eq_true_eq, List.getElem_append_left hltp]
                rcases hend with heq | ⟨_, ha2⟩
                · have heq' : q - off + len = uS.length := by rw [hfl]; exact heq
                  omega
                · simpa [ho_eq, hfl] using ha2
              · simp only [hltp, ↓reduceDIte]
            · subst hwL; simpa [ho_eq] using hB
        constructor
        · rintro (⟨o, ho⟩ | ⟨o, ho⟩)
          · exact ((hok_iff true k rfl wL1 rfl hL1 o).mp ho).2.2
          · exact ((hok_iff false l rfl wL2 rfl hL2 o).mp ho).2.2
        · intro hB
          cases hfl : flag
          · right
            refine ⟨⟨off, by simpa [hfl] using hoff⟩,
              (hok_iff false l rfl wL2 rfl hL2 ⟨off, by simpa [hfl] using hoff⟩).mpr
                ⟨hfl.symm, rfl, by simpa [hfl] using hB⟩⟩
          · left
            refine ⟨⟨off, by simpa [hfl] using hoff⟩,
              (hok_iff true k rfl wL1 rfl hL1 ⟨off, by simpa [hfl] using hoff⟩).mpr
                ⟨hfl.symm, rfl, by simpa [hfl] using hB⟩⟩
      · by_cases hq2 : q = uS.length
        · -- `q = uS.length`: `Z[q] = none`.
          rw [smMapOutBitBool_eq (hq2 := hq2)]
          have hZq : Z[q] = none := by
            dsimp only [Z]
            rw [List.getElem_append_left (by simp [hu'_len, hq2]),
              List.getElem_append_right (by simp [hu'_len, hq2])]
            simp [hu'_len, hq2]
          rw [hZq]
        · -- `q > uS.length`: `Z[q] = some v'[q - (uS.length + 1)]`.
          have hq3 : uS.length < q := by omega
          rw [smMapOutBitBool_gt (hq3 := hq3)]
          dsimp only
          let off := q - (uS.length + 1)
          have hZq : Z[q] = some (v'[off]'(by
              have : q < uS.length + 1 + v'.length := by
                simp only [Z, List.length_append, List.length_map, List.length_singleton,
                  hu'_len] at hq_lt; omega
              omega)) := by
            dsimp only [Z]
            rw [List.getElem_append_right (by simp [hu'_len]; omega)]
            simp only [List.getElem_map, List.length_append, List.length_map,
              List.length_singleton, hu'_len]
            rfl
          rw [hZq]
          have hv'_get : ∀ (l' : List Bool) (j : ℕ) (hj : j < l'.length * M),
              (l'.flatMap fun b => if b then wR1 else wR2)[j]'(by
                have hl' : (l'.flatMap fun b => if b then wR1 else wR2).length = l'.length * M := by
                  clear hj
                  induction l' with
                  | nil => simp
                  | cons c t iht =>
                    rw [List.flatMap_cons, List.length_append, iht, List.length_cons, Nat.succ_mul]
                    cases c <;> simp [hR1, hR2, Nat.add_comm]
                omega) =
              (if l'[j / M]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj))
                then wR1 else wR2)[j % M]'(by
                  cases l'[j / M]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)) <;>
                    simp [hR1, hR2, Nat.mod_lt j hM_pos]) := by
            intro l'
            induction l' with
            | nil => intro j hj; simp at hj
            | cons c t iht =>
              intro j hj
              simp only [List.flatMap_cons]
              have hcl : (if c then wR1 else wR2).length = M := by cases c <;> simp [hR1, hR2]
              by_cases hjM : j < M
              · rw [List.getElem_append_left (by omega)]
                have hd0 : j / M = 0 := Nat.div_eq_of_lt hjM
                have hm0 : j % M = j := Nat.mod_eq_of_lt hjM
                simp only [hd0, hm0, List.getElem_cons_zero]
              · have hge : M ≤ j := Nat.le_of_not_lt hjM
                rw [List.getElem_append_right (by omega)]
                have hj' : j - M < t.length * M := by
                  simp only [List.length_cons, Nat.succ_mul] at hj; omega
                have hdiv : j / M = (j - M) / M + 1 := by
                  have := Nat.div_eq_sub_div hM_pos hge; omega
                have hmod : j % M = (j - M) % M := Nat.mod_eq_sub_mod hge
                simpa [hcl, hdiv, hmod] using iht (j - M) hj'
          have hoff_lt : off < ys.length * M := by
            have := hq_lt; rw [hZ_len] at this; simp only [vS, List.length_append, List.length_map,
              Nat.add_sub_cancel_left] at this; omega
          have hdiv_lt : off / M < ys.length :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoff_lt)
          have hvget := hv'_get ys off hoff_lt
          have hq_def : t / Eopt.width = q := rfl
          have hoff_def : q - (uS.length + 1) = off := rfl
          simp only [hq_def, hoff_def]
          rw [List.getElem_append_right (Nat.le_add_right uS.length (off / M))]
          simp only [Nat.add_sub_cancel_left, vS, List.getElem_map]
          rw [show v'[off] = (ys.flatMap fun b => if b then wR1 else wR2)[off]'(by
              change off < v'.length; rw [hv'_len]; exact hoff_lt) from rfl, hvget]
          cases hysb : ys[off / M]'hdiv_lt <;> simp [b]
    constructor
    · rintro ⟨xs', ys', heq, hxs'_ne, hmem⟩
      -- Note `xs' = xs` and `ys' = ys` is not even needed: just work with `xs', ys'`!
      have hlen_uS : uS.length =
        (xs'.flatMap fun b => if b then smLeftBlock k else smLeftBlock l).length := by
        have hu'_ac : ∀ z ∈ (xs'.flatMap fun b => if b then smLeftBlock k else smLeftBlock l),
            z = .a ∨ z = .c := by
          intro z hz
          obtain ⟨b, _, hzb⟩ := List.mem_flatMap.mp hz
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true, smLeftBlock_eq, List.mem_cons,
            List.mem_replicate] at hzb
          · rcases hzb with rfl | ⟨_, rfl⟩ <;> simp
          · rcases hzb with rfl | ⟨_, rfl⟩ <;> simp
        have hv'_b : ∀ z ∈ (ys'.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2),
            z = .b1 ∨ z = .b2 := by
          intro z hz; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz; cases b <;> simp
        refine (hsplit_uniq _ (by rw [heq]; simp) fun j => ?_).symm
        split_ifs with hj
        · have h1 := congrArg (fun l => l[j.val]?) heq
          rw [List.getElem?_eq_getElem j.isLt,
            List.getElem?_eq_getElem (by rw [← heq]; exact j.isLt),
            List.getElem_append_left hj] at h1
          have h2 : (uS ++ vS)[j.val]'j.isLt =
              (xs'.flatMap fun b => if b then smLeftBlock k else smLeftBlock l)[j.val]'hj :=
            Option.some.inj h1
          have hmem := hu'_ac _ (List.getElem_mem hj)
          exact h2.symm ▸ hmem
        · have h1 := congrArg (fun l => l[j.val]?) heq
          have hlen_eq : (uS ++ vS).length =
              (xs'.flatMap fun b => if b then smLeftBlock k else smLeftBlock l).length +
              (ys'.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2).length := by
            rw [congrArg List.length heq, List.length_append]
          have hj_sub : j.val -
            (xs'.flatMap fun b => if b then smLeftBlock k else smLeftBlock l).length <
              (ys'.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2).length := by
            have hjlt : j.val < (uS ++ vS).length := j.isLt
            omega
          rw [List.getElem?_eq_getElem j.isLt,
            List.getElem?_eq_getElem (by rw [← heq]; exact j.isLt),
            List.getElem_append_right (Nat.le_of_not_lt hj)] at h1
          have h2 : (uS ++ vS)[j.val]'j.isLt =
              (ys'.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2)[
                j.val - (xs'.flatMap fun b =>
                  if b then smLeftBlock k else smLeftBlock l).length]'hj_sub :=
            Option.some.inj h1
          have hmem := hv'_b _ (List.getElem_mem hj_sub)
          exact h2.symm ▸ hmem
      have hxs_ne : xs ≠ [] := by
        intro hnil
        have : uS.length = 0 := by simp [uS, hnil]
        rw [this] at hlen_uS
        cases xs' with
        | nil => exact hxs'_ne rfl
        | cons b _ => cases b <;> simp [smLeftBlock_eq] at hlen_uS
      have hu_eq : uS = xs'.flatMap fun b => if b then smLeftBlock k else smLeftBlock l :=
        (List.append_inj heq hlen_uS).1
      have hv_eq : vS = ys'.map fun b => if b then SMAlphabet.b1 else SMAlphabet.b2 :=
        (List.append_inj heq hlen_uS).2
      have hxs_eq : xs = xs' := by
        -- Unique parsing of `uS` into `smLeftBlock k` / `smLeftBlock l` (since `k ≠ l`).
        have hparse : ∀ l₁ l₂ : List Bool,
            l₁.flatMap (fun b => if b then smLeftBlock k else smLeftBlock l) =
            l₂.flatMap (fun b => if b then smLeftBlock k else smLeftBlock l) → l₁ = l₂ := by
          intro l₁
          induction l₁ with
          | nil =>
            intro l₂ h
            cases l₂ with
            | nil => rfl
            | cons b _ => cases b <;> simp [smLeftBlock_eq] at h
          | cons b₁ t₁ ih =>
            intro l₂ h
            cases l₂ with
            | nil => cases b₁ <;> simp [smLeftBlock_eq] at h
            | cons b₂ t₂ =>
              simp only [List.flatMap_cons] at h
              have hbeq : b₁ = b₂ := by
                have hno_lt : ∀ (a b : Bool) (ta tb : List Bool),
                    (if a then k else l) < (if b then k else l) →
                    (if a then smLeftBlock k else smLeftBlock l) ++
                      ta.flatMap (fun x => if x then smLeftBlock k else smLeftBlock l) =
                    (if b then smLeftBlock k else smLeftBlock l) ++
                      tb.flatMap (fun x => if x then smLeftBlock k else smLeftBlock l) →
                    False := by
                  intro a b ta tb hlt heq'
                  have hlen1 : (if a then smLeftBlock k else smLeftBlock l).length =
                      if a then k else l := by
                    cases a <;> simp [smLeftBlock_length hk_pos, smLeftBlock_length hl_pos]
                  have hlen2 : (if b then smLeftBlock k else smLeftBlock l).length =
                      if b then k else l := by
                    cases b <;> simp [smLeftBlock_length hk_pos, smLeftBlock_length hl_pos]
                  have hget := congrArg (fun z => z[if a then k else l]?) heq'
                  have hr : ((if b then smLeftBlock k else smLeftBlock l) ++
                      tb.flatMap fun x => if x then smLeftBlock k else smLeftBlock l)[
                        if a then k else l]? = some .c := by
                    rw [List.getElem?_append_left (by omega),
                      List.getElem?_eq_getElem (by omega)]
                    have hpos1 : 0 < (if a then k else l) := by cases a <;> simpa
                    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
                      (if a then k else l) ≠ 0)
                    simp only [hm]
                    cases b <;> simp [smLeftBlock_eq]
                  cases ta with
                  | nil =>
                    have hl : ((if a then smLeftBlock k else smLeftBlock l) ++ [])[
                        if a then k else l]? = none := by
                      rw [List.append_nil, List.getElem?_eq_none (by omega)]
                    rw [List.flatMap_nil, hl, hr] at hget; cases hget
                  | cons a' ta' =>
                    have hl : ((if a then smLeftBlock k else smLeftBlock l) ++
                        (a' :: ta').flatMap fun x => if x then smLeftBlock k else smLeftBlock l)[
                          if a then k else l]? = some .a := by
                      rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self,
                        List.flatMap_cons]
                      cases a' <;> simp [smLeftBlock_eq]
                    rw [hl, hr] at hget; cases hget
                by_contra hnb
                cases b₁ <;> cases b₂
                · exact absurd rfl hnb
                · rcases lt_or_gt_of_ne hkl_ne with hlt | hgt
                  · exact hno_lt true false t₂ t₁ (by simpa using hlt) h.symm
                  · exact hno_lt false true t₁ t₂ (by simpa using hgt) h
                · rcases lt_or_gt_of_ne hkl_ne with hlt | hgt
                  · exact hno_lt true false t₁ t₂ (by simpa using hlt) h
                  · exact hno_lt false true t₂ t₁ (by simpa using hgt) h.symm
                · exact absurd rfl hnb
              subst hbeq
              exact congrArg (b₁ :: ·) (ih t₂ (List.append_cancel_left h))
        exact hparse xs xs' hu_eq
      have hys_eq : ys = ys' := by
        refine List.map_injective_iff.mpr ?_ hv_eq
        intro a b hab; cases a <;> cases b <;> simp at hab ⊢
      subst hxs_eq hys_eq
      have hp1 : 1 ≤ uS.length := by
        cases xs with
        | nil => exact absurd rfl hxs_ne
        | cons b _ => cases b <;> simp [uS, smLeftBlock_eq]
      rw [mem_smMapLangDet]
      refine ⟨uS.length, hp1, by rw [List.length_append]; exact Nat.le_add_right _ _, fun j => ?_,
        ?_⟩
      · split_ifs with hj
        · have hmem := huS_ac _ (List.getElem_mem hj)
          have hget' : (uS ++ vS)[j.val]'j.isLt = uS[j.val]'hj := List.getElem_append_left hj
          exact hget'.symm ▸ hmem
        · have hjlt : j.val < uS.length + vS.length := by
            simpa only [List.length_append] using j.isLt
          have hlt : j.val - uS.length < vS.length := by omega
          have hmem := hvS_b _ (List.getElem_mem hlt)
          have hget' : (uS ++ vS)[j.val]'j.isLt = vS[j.val - uS.length]'hlt :=
            List.getElem_append_right (Nat.le_of_not_lt hj)
          exact hget'.symm ▸ hmem
      · rw [Language.slice_eq_true_iff, hbits_eq hxs_ne, encodeWord_mem_encodeLang]
        exact hmem
    · intro hdet
      rw [mem_smMapLangDet] at hdet
      obtain ⟨p, hp1, hpr, hsp, hsl⟩ := hdet
      have hp_eq : p = uS.length := hsplit_uniq p hpr hsp
      subst hp_eq
      have hxs_ne : xs ≠ [] := by
        intro hnil; simp [uS, hnil] at hp1
      rw [Language.slice_eq_true_iff, hbits_eq hxs_ne, encodeWord_mem_encodeLang] at hsl
      exact ⟨xs, ys, rfl, hxs_ne, hsl⟩
  -- Step 3: `CDReduces Esm Eopt smMapLangDet (langOfElem V L x)`.
  have hdet_red : CDReduces Esm Eopt smMapLangDet (langOfElem V L x) :=
    smMapLangDet_cdReduces Esm Eopt wL1 wL2 wR1 wR2 hL1 hL2 hR1 hR2 hM_pos (langOfElem V L x)
  -- Step 4: Combine `hsem`, `hdet_eq`, `validSMForm_inAC0`, `{ [] } ∈ AC0`, and `hdet_red`.
  have hnil_ac0 : InAC0 Esm ({ [] } : Language SMAlphabet) := by
    refine ConstDepth.mem_iff.mpr ⟨1, fun _ => 1, by fun_prop, fun n => ?_⟩
    cases n with
    | zero =>
      refine ⟨Unbounded.constCircuit (Signature.Hom.id _) true, fun z => ?_,
        Unbounded.depth_constCircuit_le _, by rw [Unbounded.size_constCircuit]⟩
      funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
      symm; rw [Language.slice_eq_true_iff, mem_encodeLang_iff]
      exact ⟨[], Set.mem_singleton [], by simp [List.ofFn_zero]⟩
    | succ n =>
      refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false, fun z => ?_,
        Unbounded.depth_constCircuit_le _, by rw [Unbounded.size_constCircuit]⟩
      funext o; rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_constCircuit]
      symm; rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff, mem_encodeLang_iff]
      rintro ⟨w, hw, hwe⟩
      change w = [] at hw; subst hw
      have := congrArg List.length hwe; simp at this
  have henc_sup : ∀ L₁ L₂ : Language SMAlphabet,
      encodeLang Esm (L₁ ⊔ L₂) = encodeLang Esm L₁ ⊔ encodeLang Esm L₂ := by
    intro L₁ L₂; ext x; simp only [mem_encodeLang_iff]
    change (∃ w, (w ∈ L₁ ∨ w ∈ L₂) ∧ _) ↔ (∃ w, w ∈ L₁ ∧ _) ∨ (∃ w, w ∈ L₂ ∧ _)
    constructor
    · rintro ⟨w, h1 | h2, hw⟩
      · exact Or.inl ⟨w, h1, hw⟩
      · exact Or.inr ⟨w, h2, hw⟩
    · rintro (⟨w, h1, hw⟩ | ⟨w, h2, hw⟩)
      · exact ⟨w, Or.inl h1, hw⟩
      · exact ⟨w, Or.inr h2, hw⟩
  have henc_inf : ∀ L₁ L₂ : Language SMAlphabet,
      encodeLang Esm (L₁ ⊓ L₂) = encodeLang Esm L₁ ⊓ encodeLang Esm L₂ := by
    intro L₁ L₂; ext x; simp only [mem_encodeLang_iff, Language.mem_inf]
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨w, h1, rfl⟩, ⟨w, h2, rfl⟩⟩
    · rintro ⟨⟨w₁, h1, heq1⟩, ⟨w₂, h2, heq2⟩⟩
      have h12 : w₁ = w₂ := encodeWord_injective Esm (heq1.trans heq2.symm)
      exact ⟨w₁, ⟨h1, h12 ▸ h2⟩, heq1⟩
  change CDReducesBool (encodeLang Esm (smLang k l)) (encodeLang Eopt (langOfElem V L x))
  rw [hsem, hdet_eq, henc_sup, henc_inf]
  exact CDReducesBool.sup (CDReducesBool.of_mem_AC0 hnil_ac0)
    (CDReducesBool.inf (CDReducesBool.of_mem_AC0 (validSMForm_inAC0 Esm hk_pos hl_pos)) hdet_red)

/-! ### Computable parameter synthesis and Proposition `prop SM lowerbound` -/

/-- Candidate `(k, l)` pairs enumerated for fixed witness lengths `(k₀, l₀, k₀', l₀')`. -/
private def computeSMParamsCands {α Q Γ : Type} [FinEnum α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) (k₀ l₀ k₀' l₀' : ℕ) : List (ℕ × ℕ) :=
  let f := computedSyntacticHom A
  let Fb := computedSyntacticAccept A
  (wordsOfExactLen (α := α) k₀).flatMap fun u => (wordsOfExactLen (α := α) l₀).flatMap fun v =>
    if h1 : isWellMatchedBool V (u ++ v) = true then
      let c₁ : Context V := ⟨u, v, (isWellMatchedBool_iff V _).mp h1⟩
      let e := f.toFunO c₁
      if isReachableOBool (computedSyntacticExtAlgebra A) Fb e &&
          decide (e * e = e) && decide (0 < c₁.delta) then
        (wordsOfExactLen (α := α) k₀').flatMap fun u' =>
          (wordsOfExactLen (α := α) l₀').filterMap fun v' =>
            if h2 : isWellMatchedBool V (u' ++ v') = true then
              let c₂ : Context V := ⟨u', v', (isWellMatchedBool_iff V _).mp h2⟩
              if decide (f.toFunO c₂ = e) && decide (0 < c₂.delta) then
                let d₁ := c₁.delta.toNat
                let d₂ := c₂.delta.toNat
                some (3 * (d₂ * k₀) * (2 * (d₂ * l₀) + d₁ * l₀'),
                  (2 * (d₂ * k₀) + d₁ * k₀') * (3 * (d₂ * l₀)))
              else none
            else none
      else []
    else []

/-- Computable synthesis of parameters `(k, l)` with `0 < k`, `0 < l`, `k ≠ l` for Proposition
`prop SM lowerbound` (`longversion.tex:6482–6511`). -/
def computeSMParams {α Q Γ : Type} [FinEnum α] [DecidableEq α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ) : ℕ × ℕ :=
  match decideLengthSynchronous (computedSyntacticHom A) (computedSyntacticAccept A) with
  | none => (1, 2)
  | some (k₀, l₀, k₀', l₀') =>
    match computeSMParamsCands A k₀ l₀ k₀' l₀' with
    | p :: _ => p
    | [] => (1, 2)

/-- **Proposition `prop SM lowerbound`** (`longversion.tex:6482`): if a DVPA `A` recognizes a
weakly length-synchronous but non-length-synchronous VPL `L = A.language`, then
`computeSMParams A` effectively computes positive integers `k ≠ l` such that
$\mathsf{SM}_{k, l} \le_{\mathrm{cd}} L(A)$. -/
theorem prop_SM_lowerbound {α Q Γ : Type} [FinEnum α] [DecidableEq α] [FinEnum Q] [FinEnum Γ]
    {V : VPAlphabet α} (A : DVPA V Q Γ)
    (Esm : AlphabetEncoding SMAlphabet) (Eα : AlphabetEncoding α)
    (hwls : IsWeaklyLengthSynchronousVPL V A.language)
    (hnls : ¬ IsLengthSynchronousVPL V A.language) :
    0 < (computeSMParams A).1 ∧ 0 < (computeSMParams A).2 ∧
      (computeSMParams A).1 ≠ (computeSMParams A).2 ∧
      CDReduces Esm Eα (smLang (computeSMParams A).1 (computeSMParams A).2) A.language := by
  have : Finite α := Finite.of_fintype α
  have hvpl : IsVPL V A.language :=
    ⟨Q, Γ, inferInstance, Classical.decEq Q, inferInstance, Classical.decEq Γ, A, rfl⟩
  obtain ⟨iso, hbijR, hbijO, hcomp, hacc⟩ := computedSyntactic_iso A
  let f := computedSyntacticHom A
  let Fb := computedSyntacticAccept A
  have hnot_ls_hom : ¬ IsLengthSynchronousHom f { r | Fb r = true } := by
    intro hls
    apply hnls
    intro e he_reach he_idem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    obtain ⟨e₀, rfl⟩ := hbijO.2 e
    have he₀_reach : IsReachableO (computedSyntacticExtAlgebra A) { r | Fb r = true } e₀ := by
      obtain ⟨r, g, hacc_r⟩ := he_reach
      obtain ⟨r₀, rfl⟩ := hbijR.2 r
      obtain ⟨g₀, rfl⟩ := hbijO.2 g
      refine ⟨r₀, g₀, ?_⟩
      change Fb (g₀.1 (e₀.1 r₀)) = true
      rw [hacc]
      change iso.toFunR (g₀.1 (e₀.1 r₀)) ∈ syntacticAccept V A.language
      rw [← iso.map_apply, ← iso.map_apply]
      exact hacc_r
    have he₀_idem : e₀ * e₀ = e₀ := hbijO.1 (by rw [map_mul]; exact he_idem)
    have hf1 : f.toFunO c₁ = e₀ := hbijO.1 (by
      have := congrArg (fun φ => φ.toFunO c₁) hcomp
      exact this.trans hc₁)
    have hf2 : f.toFunO c₂ = e₀ := hbijO.1 (by
      have := congrArg (fun φ => φ.toFunO c₂) hcomp
      exact this.trans hc₂)
    exact hls e₀ he₀_reach he₀_idem c₁ hf1 c₂ hf2 hd₁ hd₂
  cases hdec : decideLengthSynchronous f Fb with
  | none =>
    exact absurd ((decideLengthSynchronous_spec f Fb).1.mp hdec) hnot_ls_hom
  | some quad =>
    rcases quad with ⟨k₀, l₀, k₀', l₀'⟩
    obtain ⟨hk₀, hl₀, hk₀', hl₀', hne₀, e₀, he₀_reach, he₀_idem,
      c₁₀, c₂₀, hc₁₀, hc₂₀, hd₁₀, hd₂₀, hl10, hr10, hl20, hr20⟩ :=
      (decideLengthSynchronous_spec f Fb).2 k₀ l₀ k₀' l₀' hdec
    have hcands_ne : computeSMParamsCands A k₀ l₀ k₀' l₀' ≠ [] := by
      intro hempty
      have hmem : (3 * (c₂₀.delta.toNat * k₀) * (2 * (c₂₀.delta.toNat * l₀) +
        c₁₀.delta.toNat * l₀'),
          (2 * (c₂₀.delta.toNat * k₀) + c₁₀.delta.toNat * k₀') * (3 * (c₂₀.delta.toNat * l₀))) ∈
          computeSMParamsCands A k₀ l₀ k₀' l₀' := by
        simp only [computeSMParamsCands, List.mem_flatMap]
        refine ⟨c₁₀.left, (mem_wordsOfExactLen k₀ _).mpr hl10,
          c₁₀.right, (mem_wordsOfExactLen l₀ _).mpr hr10, ?_⟩
        have hw1 : isWellMatchedBool V (c₁₀.left ++ c₁₀.right) = true :=
          (isWellMatchedBool_iff V _).mpr c₁₀.wellMatched
        simp only [hw1, ↓reduceDIte]
        have hc1_eq : (⟨c₁₀.left, c₁₀.right, (isWellMatchedBool_iff V _).mp hw1⟩ : Context V) =
          c₁₀ := Context.ext rfl rfl
        have hcond1 : (isReachableOBool (computedSyntacticExtAlgebra A) Fb (f.toFunO c₁₀) &&
            decide (f.toFunO c₁₀ * f.toFunO c₁₀ = f.toFunO c₁₀) && decide (0 < c₁₀.delta)) =
              true := by
          simp [hc₁₀, isReachableOBool_iff, he₀_reach, he₀_idem, hd₁₀]
        simp only [hc1_eq]
        change _ ∈ (if (isReachableOBool (computedSyntacticExtAlgebra A) Fb (f.toFunO c₁₀) &&
            decide (f.toFunO c₁₀ * f.toFunO c₁₀ = f.toFunO c₁₀) && decide (0 < c₁₀.delta)) = true
          then _ else [])
        simp only [hcond1, ↓reduceIte, List.mem_flatMap, List.mem_filterMap]
        refine ⟨c₂₀.left, (mem_wordsOfExactLen k₀' _).mpr hl20,
          c₂₀.right, (mem_wordsOfExactLen l₀' _).mpr hr20, ?_⟩
        have hw2 : isWellMatchedBool V (c₂₀.left ++ c₂₀.right) = true :=
          (isWellMatchedBool_iff V _).mpr c₂₀.wellMatched
        simp only [hw2, ↓reduceDIte]
        have hc2_eq : (⟨c₂₀.left, c₂₀.right, (isWellMatchedBool_iff V _).mp hw2⟩ : Context V) =
          c₂₀ := Context.ext rfl rfl
        have hcond2 : (decide (f.toFunO c₂₀ = f.toFunO c₁₀) && decide (0 < c₂₀.delta)) = true := by
          simp [hc₁₀, hc₂₀, hd₂₀]
        simp only [hc2_eq]
        change (if (decide (f.toFunO c₂₀ = f.toFunO c₁₀) && decide (0 < c₂₀.delta)) = true
          then _ else none) = some _
        simp only [hcond2, ↓reduceIte]
      rw [hempty] at hmem; cases hmem
    cases hc : computeSMParamsCands A k₀ l₀ k₀' l₀' with
    | nil => exact absurd hc hcands_ne
    | cons p rest =>
      have hres : computeSMParams A = p := by
        dsimp only [f, Fb] at hdec
        unfold computeSMParams
        rw [hdec]
        dsimp only
        rw [hc]
      have hp_mem : p ∈ computeSMParamsCands A k₀ l₀ k₀' l₀' := by rw [hc]; exact List.mem_cons_self
      simp only [computeSMParamsCands, List.mem_flatMap] at hp_mem
      obtain ⟨u, hu, v, hv, hp_in⟩ := hp_mem
      by_cases h1 : isWellMatchedBool V (u ++ v) = true
      · simp only [h1, ↓reduceDIte] at hp_in
        let c₁ : Context V := ⟨u, v, (isWellMatchedBool_iff V _).mp h1⟩
        let e := f.toFunO c₁
        change p ∈ (if (isReachableOBool (computedSyntacticExtAlgebra A) Fb e &&
            decide (e * e = e) && decide (0 < c₁.delta)) = true then _ else []) at hp_in
        cases hcond1 : (isReachableOBool (computedSyntacticExtAlgebra A) Fb e &&
            decide (e * e = e) && decide (0 < c₁.delta)) with
        | false =>
          rw [hcond1] at hp_in
          simp only [Bool.false_eq_true, ↓reduceIte] at hp_in; cases hp_in
        | true =>
          rw [hcond1] at hp_in
          simp only [↓reduceIte] at hp_in
          simp only [Bool.and_eq_true, decide_eq_true_eq, isReachableOBool_iff] at hcond1
          obtain ⟨⟨he_reach, he_idem⟩, hd₁⟩ := hcond1
          simp only [List.mem_flatMap, List.mem_filterMap] at hp_in
          obtain ⟨u', hu', v', hv', hp_in2⟩ := hp_in
          by_cases h2 : isWellMatchedBool V (u' ++ v') = true
          · simp only [h2, ↓reduceDIte] at hp_in2
            let c₂ : Context V := ⟨u', v', (isWellMatchedBool_iff V _).mp h2⟩
            change (if (decide (f.toFunO c₂ = e) && decide (0 < c₂.delta)) = true
              then _ else none) = some p at hp_in2
            cases hcond2 : (decide (f.toFunO c₂ = e) && decide (0 < c₂.delta)) with
            | false =>
              rw [hcond2] at hp_in2
              simp only [Bool.false_eq_true, ↓reduceIte] at hp_in2; cases hp_in2
            | true =>
              rw [hcond2] at hp_in2
              simp only [↓reduceIte] at hp_in2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
              obtain ⟨hc₂_eq, hd₂⟩ := hcond2
              injection hp_in2 with hp_eq
              have hu_len : u.length = k₀ := (mem_wordsOfExactLen k₀ u).mp hu
              have hv_len : v.length = l₀ := (mem_wordsOfExactLen l₀ v).mp hv
              have hu'_len : u'.length = k₀' := (mem_wordsOfExactLen k₀' u').mp hu'
              have hv'_len : v'.length = l₀' := (mem_wordsOfExactLen l₀' v').mp hv'
              let d₁ := c₁.delta.toNat
              let d₂ := c₂.delta.toNat
              have hd₁_pos : 0 < d₁ := by
                have h1' : (d₁ : ℤ) = c₁.delta := Int.toNat_of_nonneg (le_of_lt hd₁)
                omega
              have hd₂_pos : 0 < d₂ := by
                have h2' : (d₂ : ℤ) = c₂.delta := Int.toNat_of_nonneg (le_of_lt hd₂)
                omega
              let C₁ : Context V := c₁ ^ d₂
              let C₂ : Context V := c₂ ^ d₁
              have hpowL : ∀ (c : Context V) (m : ℕ), (c ^ m).left = listPow c.left m := by
                intro c m; induction m with
                | zero => simp [Context.one_left]
                | succ m ih => rw [pow_succ', Context.mul_left, ih, listPow_succ]
              have hpowR : ∀ (c : Context V) (m : ℕ), (c ^ m).right = listPow c.right m := by
                intro c m; induction m with
                | zero => simp [Context.one_right]
                | succ m ih => rw [pow_succ, Context.mul_right, ih, listPow_succ]
              have hpowD : ∀ (c : Context V) (m : ℕ), (c ^ m).delta = m * c.delta := by
                intro c m; induction m with
                | zero => simp [Context.delta_eq, WellMatched.nil.heightDelta_eq_zero]
                | succ m ih => rw [pow_succ, Context.delta_mul, ih]; push_cast; ring
              have hC₁L : C₁.left.length = d₂ * k₀ := by
                simp [C₁, hpowL, listPow_length, c₁, hu_len, Nat.mul_comm]
              have hC₁R : C₁.right.length = d₂ * l₀ := by
                simp [C₁, hpowR, listPow_length, c₁, hv_len, Nat.mul_comm]
              have hC₂L : C₂.left.length = d₁ * k₀' := by
                simp [C₂, hpowL, listPow_length, c₂, hu'_len, Nat.mul_comm]
              have hC₂R : C₂.right.length = d₁ * l₀' := by
                simp [C₂, hpowR, listPow_length, c₂, hv'_len, Nat.mul_comm]
              have hC₁D : 0 < C₁.delta := by
                rw [hpowD]; have : (0 : ℤ) < d₂ := by omega
                nlinarith
              have hCD_eq : C₁.delta = C₂.delta := by
                rw [hpowD, hpowD]
                have h1' : (d₁ : ℤ) = c₁.delta := Int.toNat_of_nonneg (le_of_lt hd₁)
                have h2' : (d₂ : ℤ) = c₂.delta := Int.toNat_of_nonneg (le_of_lt hd₂)
                rw [← h1', ← h2']; ring
              have hC_ne : C₁.left.length * C₂.right.length ≠ C₂.left.length * C₁.right.length := by
                rw [hC₁L, hC₁R, hC₂L, hC₂R]
                intro heq; apply hne₀
                have hprod_pos : 0 < d₁ * d₂ := Nat.mul_pos hd₁_pos hd₂_pos
                have : (d₁ * d₂) * (k₀ * l₀') = (d₁ * d₂) * (k₀' * l₀) := by linarith
                exact Nat.eq_of_mul_eq_mul_left hprod_pos this
              let x := iso.toFunO e
              have hx_idem : x * x = x := by dsimp only [x]; rw [← map_mul, he_idem]
              have hx_reach : IsReachableO (syntacticExtAlgebra V A.language)
                  (syntacticAccept V A.language) x := by
                obtain ⟨r₀, g₀, hr₀⟩ := he_reach
                refine ⟨iso.toFunR r₀, iso.toFunO g₀, ?_⟩
                have h1' := (hacc (g₀.1 (e.1 r₀))).mp hr₀
                change iso.toFunR (g₀.1 (e.1 r₀)) ∈ syntacticAccept V A.language at h1'
                rwa [← iso.map_apply, ← iso.map_apply] at h1'
              have hx_pow : ∀ m : ℕ, 0 < m → x ^ m = x := fun m hm => by
                induction m with
                | zero => omega
                | succ m ih =>
                  cases m with | zero => simp | succ m => rw [pow_succ, ih (Nat.succ_pos m),
                    hx_idem]
              have hC₁_map : (syntacticHom V A.language).toFunO C₁ = x := by
                rw [← hcomp]; change iso.toFunO (f.toFunO (c₁ ^ d₂)) = x
                rw [map_pow, map_pow]; exact hx_pow d₂ hd₂_pos
              have hC₂_map : (syntacticHom V A.language).toFunO C₂ = x := by
                rw [← hcomp]; change iso.toFunO (f.toFunO (c₂ ^ d₁)) = x
                rw [map_pow, hc₂_eq, map_pow]; exact hx_pow d₁ hd₁_pos
              let Eopt : AlphabetEncoding (Option α) := canonicalEncoding (Option α)
              have hred1 := smLang_cdReduces_langOfElem Esm Eopt hvpl hwls hx_reach hx_idem
                hC₁_map hC₂_map hC₁D hCD_eq hC_ne
              have hred2 := langOfElem_cdReduces Eopt Eα hvpl hx_reach
              have hred := hred1.trans hred2
              have hp_k : p.1 = 3 * C₁.left.length * (2 * C₁.right.length + C₂.right.length) := by
                rw [← hp_eq, hC₁L, hC₁R, hC₂R]
              have hp_l : p.2 = (2 * C₁.left.length + C₂.left.length) * (3 * C₁.right.length) := by
                rw [← hp_eq, hC₁L, hC₁R, hC₂L]
              rw [hres]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hp_k, hC₁L, hC₁R, hC₂R]
                have h1' : 0 < d₂ * k₀ := Nat.mul_pos hd₂_pos hk₀
                have h2' : 0 < d₂ * l₀ := Nat.mul_pos hd₂_pos hl₀
                exact Nat.mul_pos (by omega) (by omega)
              · rw [hp_l, hC₁L, hC₁R, hC₂L]
                have h1' : 0 < d₂ * k₀ := Nat.mul_pos hd₂_pos hk₀
                have h2' : 0 < d₂ * l₀ := Nat.mul_pos hd₂_pos hl₀
                exact Nat.mul_pos (by omega) (by omega)
              · rw [hp_k, hp_l]; intro heq; apply hC_ne
                have : 3 * (C₁.left.length * C₂.right.length) =
                    3 * (C₂.left.length * C₁.right.length) := by linarith
                exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) this
              · rwa [hp_k, hp_l]
          · simp only [h2] at hp_in2; cases hp_in2
      · simp only [h1] at hp_in; cases hp_in

end Papers.arxiv_2302_13116
