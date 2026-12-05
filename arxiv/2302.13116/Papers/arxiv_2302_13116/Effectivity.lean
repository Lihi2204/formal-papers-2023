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

public import Papers.arxiv_2302_13116.EffectivityLe
public import Papers.arxiv_2302_13116.MirrorDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Weak Length-Synchronicity and Complete Proposition `prop effectivity`

This module completes Section 6 of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown
Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

* Lemma `lemma Ke` (`longversion.tex:7562`): effective finite $\mathrm{Ext}$-algebra and DVPA
  recognizing
  $K_e = \{u \# \overline{u'} \mid \exists v,\; uv, u'v \in \Sigma^\triangle,\;
    \psi(\mathrm{ext}_{u,v}) = \psi(\mathrm{ext}_{u',v}) = e\}$
  (generalized cleanly to arbitrary non-surjective finite morphisms via `extReachableR` and
  allowing empty `Finset (E.O × E.O)` for the $\Sigma_{\mathrm{ret}} = \emptyset$ edge case).
* Proposition `prop weakly length effectivity` (`longversion.tex:7533` / Point 2(c) of Proposition
  `prop effectivity`): computable decision procedure `decideWeaklyLengthSynchronous` checking BOTH
  $P(K_{e \uparrow})$ and the dual $P(K'_{e \uparrow})$ via `MirrorDuality`.
* Proposition `prop effectivity` (`longversion.tex:3256`): unified packaging of all four
  effectivity results.

## Main definitions

* `doubleVPAlphabet`, `KeMonoid`, `keExtAlgebra`, `keExtHom`, `dvpaKe`, `dvpaKeUp`
* `decideWeaklyLengthSynchronous`

## Main results

* `dvpaKe_language`, `dvpaKeUp_language`: Lemma `lemma Ke`
* `decideWeaklyLengthSynchronous_iff`: Proposition `prop weakly length effectivity`
* `prop_effectivity`: Proposition `prop effectivity`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Lemma `lemma Ke`: finite Ext-algebra and DVPA for $K_e$ and $K_{e \uparrow}$ -/

/-- Doubled visibly pushdown alphabet $\Sigma \sqcup \overline{\Sigma}$. -/
@[expose] def doubleVPAlphabet {α : Type*} (V : VPAlphabet α) : VPAlphabet (α ⊕ α) where
  kind
    | Sum.inl a => V.kind a
    | Sum.inr a => (revVPAlphabet V).kind a

/-- Carrier monoid $R' = \{1\} \sqcup R \sqcup \overline{R} \sqcup \mathcal{P}(O^2) \sqcup \{\bot\}$
for Lemma `lemma Ke` (`longversion.tex:7626`, allowing $\emptyset$ for $\Sigma_{\mathrm{ret}} =
\emptyset$). -/
inductive KeMonoid (R O : Type) : Type
  /-- Fresh monoid identity $1$. -/
  | one
  /-- Copy of $R$ for non-empty words in $\Sigma^\triangle$. -/
  | left (r : R)
  /-- Mirror copy $\overline{R}$ for non-empty words in $\overline{\Sigma}^\triangle$. -/
  | right (r : R)
  /-- Subset $S \subseteq O^2$ tracking pairs
  $(\psi(\mathrm{ext}_{u,v}), \psi(\mathrm{ext}_{u',v}))$. -/
  | mid (S : Finset (O × O))
  /-- Fresh zero element $\bot$. -/
  | bot
  deriving DecidableEq

/-- Explicit `FinEnum` instance on `KeMonoid R O`. -/
instance instFinEnumKeMonoid (R O : Type) [FinEnum R] [FinEnum O] :
    FinEnum (KeMonoid R O) :=
  FinEnum.ofList
    ([.one, .bot] ++
      (FinEnum.toList R).map .left ++
      (FinEnum.toList R).map .right ++
      (FinEnum.toList (Finset (O × O))).map .mid)
    (fun x => by
      cases x with
      | one => simp
      | bot => simp
      | left r => simp [FinEnum.mem_toList]
      | right r => simp [FinEnum.mem_toList]
      | mid S => simp [FinEnum.mem_toList])

/-- Monoid structure on `KeMonoid R E.O` (`longversion.tex:7631–7708`). -/
def keMonoidMul {R : Type} [Monoid R] (E : ExtAlgebra R) [DecidableEq E.O] :
    KeMonoid R E.O → KeMonoid R E.O → KeMonoid R E.O
  | .one, y => y
  | x, .one => x
  | .left r₁, .left r₂ => .left (r₁ * r₂)
  | .right r₁, .right r₂ => .right (r₂ * r₁)
  | .left r, .mid S => .mid (S.image fun p => (E.leftMulElem r * p.1, p.2))
  | .mid S, .right r => .mid (S.image fun p => (p.1, E.leftMulElem r * p.2))
  | _, _ => .bot

instance instMonoidKeMonoid {R : Type} [Monoid R] {E : ExtAlgebra R} [DecidableEq E.O] :
    Monoid (KeMonoid R E.O) where
  one := .one
  mul := keMonoidMul E
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by
    cases x with
    | one | bot => cases y <;> cases z <;> rfl
    | left a => cases y with
      | left b => cases z with
        | left c => exact congrArg KeMonoid.left (mul_assoc a b c)
        | mid S =>
          change KeMonoid.mid _ = KeMonoid.mid _; congr 1; rw [Finset.image_image]
          exact Finset.image_congr fun p _ => by
            simp only [Function.comp_apply, E.leftMulElem_mul, mul_assoc]
        | _ => rfl
      | mid S => cases z with
        | right c =>
          change KeMonoid.mid _ = KeMonoid.mid _
          congr 1; rw [Finset.image_image, Finset.image_image]; rfl
        | _ => rfl
      | _ => cases z <;> rfl
    | right a => cases y with
      | right b => cases z with
        | right c => exact congrArg KeMonoid.right (mul_assoc c b a).symm
        | _ => rfl
      | _ => cases z <;> rfl
    | mid S => cases y with
      | right b => cases z with
        | right c =>
          change KeMonoid.mid _ = KeMonoid.mid _; congr 1; rw [Finset.image_image]
          exact Finset.image_congr fun p _ => by
            simp only [Function.comp_apply, E.leftMulElem_mul, mul_assoc]
        | _ => rfl
      | _ => cases z <;> rfl

/-- The full $\mathrm{Ext}$-algebra $(R', (R')^{R'})$ for Lemma `lemma Ke`. -/
@[expose] def keExtAlgebra (R : Type) [Monoid R] (E : ExtAlgebra R) [DecidableEq E.O] :
    ExtAlgebra (KeMonoid R E.O) :=
  ExtAlgebra.full (KeMonoid R E.O)

/-- The morphism $(\varphi', \psi')$ on `markedVPAlphabet (doubleVPAlphabet V)` from Lemma
`lemma Ke` (`longversion.tex:7711–7770`), using `extReachableR f` rather than all of `R`. -/
def keExtHom {α R : Type} [FinEnum α] [Monoid R] [FinEnum R] [DecidableEq R]
    {V : VPAlphabet α} {E : ExtAlgebra R} [DecidableEq E.O] (f : FreeExtHom V E) :
    FreeExtHom (markedVPAlphabet (doubleVPAlphabet V)) (keExtAlgebra R E) :=
  let reachR := (extReachableR f).toFinset
  let rets := ((FinEnum.toList α).filter fun b => decide (V.IsRet b)).toFinset
  freeExtHomOfGenerators
    (fun c =>
      match c.1, c.2 with
      | none, _ => .mid (reachR.image fun r => (E.rightMulElem r, E.rightMulElem r))
      | some (Sum.inl a), ha => .left (f.toFunR ⟨[a], .int ha⟩)
      | some (Sum.inr a), ha =>
        let ha' : V.IsInt a :=
          (revVPAlphabet_isInt V a).mp ((markedVPAlphabet_isInt_some _ _).mp ha)
        .right (f.toFunR ⟨[a], .int ha'⟩))
    (fun x y =>
      match x.1, x.2, y.1, y.2 with
      | some (Sum.inl a), ha, some (Sum.inl b), hb =>
        let op := f.toFunO (Context.ofCallRet ha hb)
        ⟨fun m =>
          match m with
          | .one => .left (op.1 1)
          | .left r => .left (op.1 r)
          | _ => .bot, trivial⟩
      | some (Sum.inr b), hb, some (Sum.inr a), ha =>
        let hb' : V.IsRet b :=
          (revVPAlphabet_isCall V b).mp ((markedVPAlphabet_isCall_some _ _).mp hb)
        let ha' : V.IsCall a :=
          (revVPAlphabet_isRet V a).mp ((markedVPAlphabet_isRet_some _ _).mp ha)
        let op := f.toFunO (Context.ofCallRet ha' hb')
        ⟨fun m =>
          match m with
          | .one => .right (op.1 1)
          | .right r => .right (op.1 r)
          | _ => .bot, trivial⟩
      | some (Sum.inl a), ha, some (Sum.inr a'), ha' =>
        let ha'' : V.IsCall a' :=
          (revVPAlphabet_isRet V a').mp ((markedVPAlphabet_isRet_some _ _).mp ha')
        ⟨fun m =>
          match m with
          | .mid S =>
            .mid (rets.biUnion fun b =>
              if hb : V.IsRet b then
                reachR.biUnion fun r =>
                  S.image fun p =>
                    (E.rightMulElem r * f.toFunO (Context.ofCallRet ha hb) * p.1,
                     E.rightMulElem r * f.toFunO (Context.ofCallRet ha'' hb) * p.2)
              else ∅)
          | _ => .bot, trivial⟩
      | some (Sum.inr _), _, some (Sum.inl _), _ => ⟨fun _ => .bot, trivial⟩
      | none, hx, _, _ => absurd hx (by simp [VPAlphabet.isCall_iff])
      | _, _, none, hy => absurd hy (by simp [VPAlphabet.isRet_iff]))

/-- Helper: height-drop splitting lemma for the simultaneous stair step in `lemma Ke`.
Given `a, a' ∈ Σ_call`, `u, u', v ∈ Σ^*` with `a :: u ++ v ∈ Σ^△`, `a' :: u' ++ v ∈ Σ^△`, and
`Δ(u) = Δ(u')` with every prefix of `u` and `u'` having `Δ ≥ 0`, there exist `v', b, z` such that
`v = v' ++ [b] ++ z`, `b ∈ Σ_ret`, `u ++ v' ∈ Σ^△`, `u' ++ v' ∈ Σ^△`, and `z ∈ Σ^△`. -/
private theorem split_shared_return {α : Type*} {V : VPAlphabet α}
    {a : α} {u u' v : List α} (ha : V.IsCall a)
    (h1 : WellMatched V (a :: u ++ v))
    (hpref_u : ∀ p q, u = p ++ q → 0 ≤ heightDelta V p)
    (hpref_u' : ∀ p q, u' = p ++ q → 0 ≤ heightDelta V p)
    (hd_eq : heightDelta V u = heightDelta V u') :
    ∃ (v' : List α) (b : α) (z : List α),
      v = v' ++ [b] ++ z ∧ V.IsRet b ∧
      WellMatched V (u ++ v') ∧ WellMatched V (u' ++ v') ∧ WellMatched V z := by
  have hdu_nn : 0 ≤ heightDelta V u := by simpa using hpref_u u [] (by simp)
  -- Find the shortest prefix of `v` reaching height delta `-(heightDelta V u + 1)`!
  have hex_drop : ∃ k ≤ v.length, heightDelta V (v.take k) = -(heightDelta V u + 1) := by
    refine ⟨v.length, le_refl _, ?_⟩
    rw [List.take_length]
    have h0 := h1.heightDelta_eq_zero
    rw [List.cons_append, heightDelta_cons, V.letterDelta_call ha, heightDelta_append] at h0
    omega
  classical
  let k := Nat.find hex_drop
  have hk_spec : k ≤ v.length ∧ heightDelta V (v.take k) = -(heightDelta V u + 1) :=
    Nat.find_spec hex_drop
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have h := hk_spec.2
    rw [hk0, List.take_zero, WellMatched.nil.heightDelta_eq_zero] at h
    omega
  have hk_min : ∀ j < k, -(heightDelta V u) ≤ heightDelta V (v.take j) := by
    intro j hj
    -- Every prefix of `a :: u ++ v` has `heightDelta ≥ 0`, so `1 + Δ(u) + Δ(v.take j) ≥ 0`
    have hnn := h1.prefix_heightDelta_nonneg (a :: (u ++ v.take j)) (v.drop j) (by
      simp only [List.cons_append, List.append_assoc, List.take_append_drop])
    rw [heightDelta_cons, V.letterDelta_call ha, heightDelta_append] at hnn
    have hne : heightDelta V (v.take j) ≠ -(heightDelta V u + 1) := fun heq =>
      Nat.find_min hex_drop hj ⟨le_trans (le_of_lt hj) hk_spec.1, heq⟩
    omega
  let v' := v.take (k - 1)
  let b := v[k - 1]'(by omega)
  let z := v.drop k
  have hv_split : v = v' ++ [b] ++ z := by
    have h1 : v.take k = v' ++ [b] := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [List.take_succ_eq_append_getElem (by omega)]
    rw [← h1, List.take_append_drop]
  have htake_k : v.take k = v' ++ [b] := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [List.take_succ_eq_append_getElem (by omega)]
  have hv'_hd : heightDelta V v' = -heightDelta V u ∧ V.IsRet b := by
    have hge : -(heightDelta V u) ≤ heightDelta V v' := hk_min (k - 1) (by omega)
    have htot := hk_spec.2
    rw [htake_k, heightDelta_append, heightDelta_singleton] at htot
    cases hkb : V.kind b with
    | call => rw [V.letterDelta_call hkb] at htot; omega
    | int => rw [V.letterDelta_int hkb] at htot; omega
    | ret =>
      rw [V.letterDelta_ret hkb] at htot
      exact ⟨by omega, hkb⟩
  have hwm_uv' : ∀ (w : List α), (∀ p q, w = p ++ q → 0 ≤ heightDelta V p) →
      heightDelta V w = heightDelta V u → WellMatched V (w ++ v') := by
    intro w hpref hw_hd
    rw [wellMatched_iff_heightDelta]
    refine ⟨by rw [heightDelta_append, hw_hd, hv'_hd.1]; omega, fun p q hpq => ?_⟩
    by_cases hle : p.length ≤ w.length
    · have hp_eq : p = w.take p.length := by
        have := congrArg (List.take p.length) hpq
        rw [List.take_left, List.take_append_of_le_length hle] at this
        exact this.symm
      exact hpref p (w.drop p.length) (by
        conv_lhs => rw [← List.take_append_drop p.length w]
        rw [← hp_eq])
    · have hw_lt : w.length < p.length := Nat.lt_of_not_ge hle
      have hp_sp : p = w ++ p.drop w.length := by
        have htake : p.take w.length = w := by
          have := congrArg (List.take w.length) hpq
          rw [List.take_left, List.take_append_of_le_length (le_of_lt hw_lt)] at this
          exact this.symm
        conv_lhs => rw [← List.take_append_drop w.length p, htake]
      have hv'_sp : v' = p.drop w.length ++ q := by
        rw [hp_sp, List.append_assoc] at hpq
        exact List.append_cancel_left hpq
      have hplen : (p.drop w.length).length ≤ k - 1 := by
        have := congrArg List.length hv'_sp
        have hv'len : v'.length = k - 1 := List.length_take_of_le (by omega)
        simp only [List.length_append] at this; omega
      have hp_take : p.drop w.length = v.take (p.drop w.length).length := by
        have h1 := congrArg (List.take (p.drop w.length).length) hv'_sp
        rw [List.take_left] at h1
        dsimp only [v'] at h1
        rw [List.take_take, min_eq_left hplen] at h1
        exact h1.symm
      rw [hp_sp, heightDelta_append, hw_hd, hp_take]
      have := hk_min (p.drop w.length).length (by omega)
      omega
  have hwm_z : WellMatched V z := by
    rw [wellMatched_iff_heightDelta]
    have h0 := h1.heightDelta_eq_zero
    rw [List.cons_append, heightDelta_cons, V.letterDelta_call ha, heightDelta_append,
      hv_split, ← htake_k, heightDelta_append, hk_spec.2] at h0
    refine ⟨by omega, fun p q hpq => ?_⟩
    have hnn := h1.prefix_heightDelta_nonneg ((a :: u) ++ v.take k ++ p) q (by
      rw [List.cons_append, List.append_assoc, List.append_assoc, ← hpq]
      simp only [z, List.take_append_drop, List.cons_append])
    rw [heightDelta_append, heightDelta_append, heightDelta_cons, V.letterDelta_call ha,
      hk_spec.2] at hnn
    omega
  exact ⟨v', b, z, hv_split, hv'_hd.2, hwm_uv' u hpref_u rfl, hwm_uv' u' hpref_u' hd_eq.symm, hwm_z⟩

/-- Exact 5-case evaluation formula for `keExtHom f` (`longversion.tex:7794–8018`). -/
theorem keExtHom_apply {α R : Type} [FinEnum α] [Monoid R] [FinEnum R] [DecidableEq R]
    {V : VPAlphabet α} {E : ExtAlgebra R} [DecidableEq E.O] (f : FreeExtHom V E)
    (w : WellMatchedWord (markedVPAlphabet (doubleVPAlphabet V))) :
    (w.val = [] → (keExtHom f).toFunR w = .one) ∧
    (∀ u : List α, u ≠ [] → w.val = u.map (some ∘ Sum.inl) →
      ∃ hu : WellMatched V u, (keExtHom f).toFunR w = .left (f.toFunR ⟨u, hu⟩)) ∧
    (∀ u' : List α, u' ≠ [] → w.val = u'.reverse.map (some ∘ Sum.inr) →
      ∃ hu' : WellMatched V u', (keExtHom f).toFunR w = .right (f.toFunR ⟨u', hu'⟩)) ∧
    (∀ u u' : List α,
      w.val = u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr) →
      ∃ S : Finset (E.O × E.O), (keExtHom f).toFunR w = .mid S ∧
        ∀ p : E.O × E.O, p ∈ S ↔
          ∃ (v : List α) (h1 : WellMatched V (u ++ v)) (h2 : WellMatched V (u' ++ v)),
            f.toFunO ⟨u, v, h1⟩ = p.1 ∧ f.toFunO ⟨u', v, h2⟩ = p.2) ∧
    (w.val ≠ [] →
      (¬ ∃ u : List α, w.val = u.map (some ∘ Sum.inl)) →
      (¬ ∃ u' : List α, w.val = u'.reverse.map (some ∘ Sum.inr)) →
      (¬ ∃ u u' : List α,
        w.val = u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr)) →
      (keExtHom f).toFunR w = .bot) := by
  have hhdL : ∀ x : List α,
      heightDelta (markedVPAlphabet (doubleVPAlphabet V)) (x.map (some ∘ Sum.inl)) =
        heightDelta V x := by
    intro x
    induction x with
    | nil => simp [WellMatched.nil.heightDelta_eq_zero]
    | cons a x ih => simp [heightDelta_cons, ih]; rfl
  have hhdR : ∀ x : List α,
      heightDelta (markedVPAlphabet (doubleVPAlphabet V)) (x.map (some ∘ Sum.inr)) =
        heightDelta (revVPAlphabet V) x := by
    intro x
    induction x with
    | nil => simp [WellMatched.nil.heightDelta_eq_zero]
    | cons a x ih => simp [heightDelta_cons, ih]; rfl
  have hwm_inl : ∀ {u : List α},
      WellMatched (markedVPAlphabet (doubleVPAlphabet V)) (u.map (some ∘ Sum.inl)) →
      WellMatched V u := by
    intro u hu
    rw [wellMatched_iff_heightDelta] at hu ⊢
    refine ⟨by rw [← hhdL]; exact hu.1, fun p q hpq => ?_⟩
    rw [← hhdL]
    exact hu.2 (p.map (some ∘ Sum.inl)) (q.map (some ∘ Sum.inl)) (by rw [hpq, List.map_append])
  have hwm_inr : ∀ {u' : List α},
      WellMatched (markedVPAlphabet (doubleVPAlphabet V)) (u'.reverse.map (some ∘ Sum.inr)) →
      WellMatched V u' := by
    intro u' hu'
    rw [← wellMatched_reverse_iff, wellMatched_iff_heightDelta]
    rw [wellMatched_iff_heightDelta] at hu'
    refine ⟨by rw [← hhdR]; exact hu'.1, fun p q hpq => ?_⟩
    rw [← hhdR]
    exact hu'.2 (p.map (some ∘ Sum.inr)) (q.map (some ∘ Sum.inr)) (by rw [hpq, List.map_append])
  have hsplit_hd : ∀ {u u' : List α},
      WellMatched (markedVPAlphabet (doubleVPAlphabet V))
        (u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr)) →
      heightDelta V u = heightDelta V u' ∧
      (∀ p q, u = p ++ q → 0 ≤ heightDelta V p) ∧
      (∀ p q, u' = p ++ q → 0 ≤ heightDelta V p) := by
    intro u u' hwm
    have h0 := hwm.heightDelta_eq_zero
    rw [heightDelta_append, heightDelta_append, heightDelta_singleton, hhdL, hhdR,
      heightDelta_revVPAlphabet] at h0
    have hnone : (markedVPAlphabet (doubleVPAlphabet V)).letterDelta none = 0 := rfl
    rw [hnone] at h0
    refine ⟨by omega, fun p q hpq => ?_, fun p q hpq => ?_⟩
    · have hnn := hwm.prefix_heightDelta_nonneg (p.map (some ∘ Sum.inl))
        (q.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr))
        (by rw [hpq, List.map_append]; simp [List.append_assoc])
      rwa [hhdL] at hnn
    · have hnn := hwm.prefix_heightDelta_nonneg
        (u.map (some ∘ Sum.inl) ++ [none] ++ q.reverse.map (some ∘ Sum.inr))
        (p.reverse.map (some ∘ Sum.inr))
        (by rw [hpq, List.reverse_append, List.map_append]; simp only [List.append_assoc])
      rw [heightDelta_append, heightDelta_append, heightDelta_singleton, hhdL, hhdR,
        heightDelta_revVPAlphabet, hnone] at hnn
      have hdu' : heightDelta V u' = heightDelta V p + heightDelta V q := by
        rw [hpq, heightDelta_append]
      omega
  have hwm_append_left : ∀ {u₁ z : List α}, WellMatched V u₁ →
      (WellMatched V (u₁ ++ z) ↔ WellMatched V z) := by
    intro u₁ z hu₁
    constructor
    · intro h
      rw [wellMatched_iff_heightDelta] at h ⊢
      refine ⟨by have := h.1; rw [heightDelta_append, hu₁.heightDelta_eq_zero] at this; omega,
        fun p q hpq => ?_⟩
      have hnn := h.2 (u₁ ++ p) q (by rw [hpq, List.append_assoc])
      rw [heightDelta_append, hu₁.heightDelta_eq_zero] at hnn; omega
    · exact fun hz => .append hu₁ hz
  have hclass : ∀ l : List (Option (α ⊕ α)),
      l = [] ∨
      (∃ u : List α, u ≠ [] ∧ l = u.map (some ∘ Sum.inl)) ∨
      (∃ u' : List α, u' ≠ [] ∧ l = u'.reverse.map (some ∘ Sum.inr)) ∨
      (∃ u u' : List α,
        l = u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr)) ∨
      (l ≠ [] ∧
        (¬ ∃ u : List α, l = u.map (some ∘ Sum.inl)) ∧
        (¬ ∃ u' : List α, l = u'.reverse.map (some ∘ Sum.inr)) ∧
        (¬ ∃ u u' : List α,
          l = u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr))) := by
    intro l
    by_cases h0 : l = []
    · exact Or.inl h0
    · by_cases h1 : ∃ u : List α, l = u.map (some ∘ Sum.inl)
      · obtain ⟨u, rfl⟩ := h1
        exact Or.inr (Or.inl ⟨u, fun hu => h0 (by simp [hu]), rfl⟩)
      · by_cases h2 : ∃ u' : List α, l = u'.reverse.map (some ∘ Sum.inr)
        · obtain ⟨u', rfl⟩ := h2
          exact Or.inr (Or.inr (Or.inl ⟨u', fun hu => h0 (by simp [hu]), rfl⟩))
        · by_cases h3 : ∃ u u' : List α,
              l = u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3⟩)))
  have hsplit_inj : ∀ {u₁ u₁' u₂ u₂' : List α},
      u₁.map (some ∘ Sum.inl) ++ [none] ++ u₁'.reverse.map (some ∘ Sum.inr) =
      u₂.map (some ∘ Sum.inl) ++ [none] ++ u₂'.reverse.map (some ∘ Sum.inr) →
      u₁ = u₂ ∧ u₁' = u₂' := by
    intro u₁ u₁' u₂ u₂' h
    have hlen : u₁.length = u₂.length := by
      by_contra hne
      wlog hlt : u₁.length < u₂.length generalizing u₁ u₁' u₂ u₂'
      · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
      have hget := congrArg (fun l => l[u₁.length]?) h
      have hl : (u₁.map (some ∘ Sum.inl) ++ [none] ++
          u₁'.reverse.map (some ∘ Sum.inr))[u₁.length]? = some none := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      have hr : (u₂.map (some ∘ Sum.inl) ++ [none] ++
          u₂'.reverse.map (some ∘ Sum.inr))[u₁.length]? =
          some (some (Sum.inl u₂[u₁.length])) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt]; rfl
      rw [hl, hr] at hget; cases hget
    have h' : u₁.map (some ∘ Sum.inl) ++ (none :: u₁'.reverse.map (some ∘ Sum.inr)) =
        u₂.map (some ∘ Sum.inl) ++ (none :: u₂'.reverse.map (some ∘ Sum.inr)) := by
      simpa [List.append_assoc] using h
    have ⟨h1, h2⟩ := List.append_inj h' (by simp [hlen])
    have hu := List.map_injective_iff.mpr
      ((Option.some_injective (α ⊕ α)).comp Sum.inl_injective) h1
    have hu'r := List.map_injective_iff.mpr
      ((Option.some_injective (α ⊕ α)).comp Sum.inr_injective) (List.cons.inj h2).2
    exact ⟨hu, List.reverse_injective hu'r⟩
  have hmain : ∀ {val : List (Option (α ⊕ α))}
      (prop : WellMatched (markedVPAlphabet (doubleVPAlphabet V)) val),
      (val = [] → (keExtHom f).toFunR ⟨val, prop⟩ = .one) ∧
      (∀ u : List α, u ≠ [] → val = u.map (some ∘ Sum.inl) →
        ∃ hu : WellMatched V u, (keExtHom f).toFunR ⟨val, prop⟩ = .left (f.toFunR ⟨u, hu⟩)) ∧
      (∀ u' : List α, u' ≠ [] → val = u'.reverse.map (some ∘ Sum.inr) →
        ∃ hu' : WellMatched V u', (keExtHom f).toFunR ⟨val, prop⟩ = .right (f.toFunR ⟨u', hu'⟩)) ∧
      (∀ u u' : List α,
        val = u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr) →
        ∃ S : Finset (E.O × E.O), (keExtHom f).toFunR ⟨val, prop⟩ = .mid S ∧
          ∀ p : E.O × E.O, p ∈ S ↔
            ∃ (v : List α) (h1 : WellMatched V (u ++ v)) (h2 : WellMatched V (u' ++ v)),
              f.toFunO ⟨u, v, h1⟩ = p.1 ∧ f.toFunO ⟨u', v, h2⟩ = p.2) ∧
      (val ≠ [] →
        (¬ ∃ u : List α, val = u.map (some ∘ Sum.inl)) →
        (¬ ∃ u' : List α, val = u'.reverse.map (some ∘ Sum.inr)) →
        (¬ ∃ u u' : List α,
          val = u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr)) →
        (keExtHom f).toFunR ⟨val, prop⟩ = .bot) := by
    intro val prop
    induction prop with
    | nil =>
      refine ⟨fun _ => by rw [show (⟨[], .nil⟩ : WellMatchedWord _) = 1 from rfl, map_one]; rfl,
        fun u hu h => absurd (List.map_eq_nil_iff.mp h.symm) hu,
        fun u' hu' h => absurd (List.reverse_eq_nil_iff.mp (List.map_eq_nil_iff.mp h.symm)) hu',
        fun u u' h => absurd (congrArg List.length h) (by simp),
        fun h => absurd rfl h⟩
    | @int c hc =>
      cases c with
      | none =>
        refine ⟨(fun h => nomatch h), fun u _ h => ?_, fun u' _ h => ?_,
          fun u u' h => ?_, fun _ _ _ h3 => absurd ⟨[], [], rfl⟩ h3⟩
        · exfalso
          have hmem : (none : Option (α ⊕ α)) ∈ u.map (some ∘ Sum.inl) := by rw [← h]; simp
          simp at hmem
        · exfalso
          have hmem : (none : Option (α ⊕ α)) ∈ u'.reverse.map (some ∘ Sum.inr) := by
            rw [← h]; simp
          simp at hmem
        · obtain ⟨rfl, rfl⟩ := hsplit_inj (by simpa using h :
            ([] : List α).map (some ∘ Sum.inl) ++ [none] ++
              ([] : List α).reverse.map (some ∘ Sum.inr) = _)
          refine ⟨(extReachableR f).toFinset.image (fun r => (E.rightMulElem r, E.rightMulElem r)),
            ?_, ?_⟩
          · unfold keExtHom; rw [freeExtHomOfGenerators_int _ _ none hc]
          · intro p
            simp only [Finset.mem_image, List.mem_toFinset, extReachableR_mem_iff]
            constructor
            · rintro ⟨r, ⟨w₀, rfl⟩, rfl⟩
              refine ⟨w₀.val, w₀.prop, w₀.prop, ?_, ?_⟩
              · have : (⟨[], w₀.val, w₀.prop⟩ : Context V) = Context.ofRight w₀ :=
                  Context.ext rfl rfl
                rw [this, f.map_rightMul]
              · have : (⟨[], w₀.val, w₀.prop⟩ : Context V) = Context.ofRight w₀ :=
                  Context.ext rfl rfl
                rw [this, f.map_rightMul]
            · rintro ⟨v, hv, _, hp1, hp2⟩
              refine ⟨f.toFunR ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, ?_⟩
              have hc_eq : (⟨[], v, hv⟩ : Context V) = Context.ofRight ⟨v, hv⟩ :=
                Context.ext rfl rfl
              rw [hc_eq, f.map_rightMul] at hp1 hp2
              exact Prod.ext hp1 hp2
      | some s =>
        cases s with
        | inl a =>
          refine ⟨(fun h => nomatch h), fun u _ hu => ?_, fun u' _ hu' => ?_,
            fun u u' h => ?_, fun _ h1 _ _ => absurd ⟨[a], rfl⟩ h1⟩
          · cases u with
            | nil => simp at hu
            | cons a' rest =>
              cases rest with
              | nil =>
                simp only [List.map_cons, List.map_nil, Function.comp_apply, List.cons.injEq] at hu
                injection hu.1 with h1; injection h1 with ha_eq; subst ha_eq
                refine ⟨.int hc, ?_⟩
                unfold keExtHom; rw [freeExtHomOfGenerators_int _ _ (some (Sum.inl a)) hc]
              | cons _ _ => simp at hu
          · exfalso
            have hmem : some (Sum.inl a) ∈ u'.reverse.map (some ∘ Sum.inr) := by rw [← hu']; simp
            simp at hmem
          · exfalso
            have hmem : (none : Option (α ⊕ α)) ∈ [some (Sum.inl a)] := by rw [h]; simp
            simp at hmem
        | inr a =>
          have ha' : V.IsInt a :=
            (revVPAlphabet_isInt V a).mp ((markedVPAlphabet_isInt_some _ _).mp hc)
          refine ⟨(fun h => nomatch h), fun u _ hu => ?_, fun u' _ hu' => ?_,
            fun u u' h => ?_, fun _ _ h2 _ => absurd ⟨[a], rfl⟩ h2⟩
          · exfalso
            have hmem : some (Sum.inr a) ∈ u.map (some ∘ Sum.inl) := by rw [← hu]; simp
            simp at hmem
          · cases hr : u'.reverse with
            | nil => rw [hr] at hu'; simp at hu'
            | cons a' rest =>
              cases rest with
              | nil =>
                rw [hr] at hu'
                simp only [List.map_cons, List.map_nil, Function.comp_apply, List.cons.injEq] at hu'
                injection hu'.1 with h1; injection h1 with ha_eq; subst ha_eq
                have hu'_eq : u' = [a] := by
                  have := congrArg List.reverse hr; simpa using this
                subst hu'_eq
                refine ⟨.int ha', ?_⟩
                unfold keExtHom; rw [freeExtHomOfGenerators_int _ _ (some (Sum.inr a)) hc]
              | cons _ _ => rw [hr] at hu'; simp at hu'
          · exfalso
            have hmem : (none : Option (α ⊕ α)) ∈ [some (Sum.inr a)] := by rw [h]; simp
            simp at hmem
    | @wrap x y inner hx hy hinner ih =>
      have hw_eq : (⟨[x] ++ inner ++ [y], .wrap hx hy hinner⟩ :
          WellMatchedWord (markedVPAlphabet (doubleVPAlphabet V))) =
          (Context.ofCallRet hx hy).apply ⟨inner, hinner⟩ :=
        WellMatchedWord.ext (Context.ofCallRet_apply hx hy ⟨inner, hinner⟩).symm
      have hstep : (keExtHom f).toFunR ⟨[x] ++ inner ++ [y], .wrap hx hy hinner⟩ =
          ((keExtHom f).toFunO (Context.ofCallRet hx hy)).1
            ((keExtHom f).toFunR ⟨inner, hinner⟩) := by
        rw [hw_eq, ← (keExtHom f).map_apply]
      refine ⟨fun h => by simp at h, fun u hu_ne hu => ?_, fun u' hu'_ne hu' => ?_,
        fun u u' huu' => ?_, fun _ h1 h2 h3 => ?_⟩
      · have hwm : WellMatched V u := hwm_inl (hu ▸ .wrap hx hy hinner)
        cases x with
        | none => exact absurd hx (by simp [VPAlphabet.isCall_iff])
        | some sx =>
          cases sx with
          | inr a =>
            exfalso
            have : some (Sum.inr a) ∈ u.map (some ∘ Sum.inl) := by rw [← hu]; simp
            simp at this
          | inl a =>
            cases y with
            | none => exact absurd hy (by simp [VPAlphabet.isRet_iff])
            | some sy =>
              cases sy with
              | inr b =>
                exfalso
                have : some (Sum.inr b) ∈ u.map (some ∘ Sum.inl) := by rw [← hu]; simp
                simp at this
              | inl b =>
                cases u with
                | nil => exact absurd rfl hu_ne
                | cons a' rest =>
                  simp only [List.cons_append, List.nil_append, List.map_cons, Function.comp_apply,
                    List.cons.injEq] at hu
                  obtain ⟨h1a, hrest⟩ := hu
                  injection h1a with h2a; injection h2a with ha_eq; subst ha_eq
                  have haV : V.IsCall a := hx
                  have hbV : V.IsRet b := hy
                  have hne : rest ≠ [] := by intro hemp; rw [hemp] at hrest; simp at hrest
                  have hsp : rest = rest.dropLast ++ [rest.getLast hne] :=
                    (List.dropLast_append_getLast hne).symm
                  rw [hsp, List.map_append, List.map_singleton] at hrest
                  have hlen := congrArg List.length hrest
                  simp only [List.length_append, List.length_singleton] at hlen
                  have ⟨hin_eq, hb_eq⟩ := List.append_inj hrest (by omega)
                  have hb_val : b = rest.getLast hne := by
                    have h1 := (List.cons.inj hb_eq).1
                    injection h1 with h2; injection h2
                  refine ⟨hwm, ?_⟩
                  rw [hstep]
                  by_cases hdl : rest.dropLast = []
                  · have hin_nil : inner = [] := by rw [hin_eq, hdl]; rfl
                    rw [ih.1 hin_nil]
                    unfold keExtHom
                    rw [freeExtHomOfGenerators_callRet _ _
                      (some (Sum.inl a)) (some (Sum.inl b)) hx hy]
                    have hu_ab : (⟨a :: rest, hwm⟩ : WellMatchedWord V) =
                        (Context.ofCallRet haV hbV).apply 1 := by
                      apply WellMatchedWord.ext
                      dsimp only; rw [Context.ofCallRet_apply, hsp, hdl, ← hb_val]; rfl
                    rw [hu_ab, ← f.map_apply, map_one]
                  · obtain ⟨hu_in, hval_in⟩ := ih.2.1 rest.dropLast hdl hin_eq
                    rw [hval_in]
                    unfold keExtHom
                    rw [freeExtHomOfGenerators_callRet _ _
                      (some (Sum.inl a)) (some (Sum.inl b)) hx hy]
                    have hu_ab : (⟨a :: rest, hwm⟩ : WellMatchedWord V) =
                        (Context.ofCallRet haV hbV).apply ⟨rest.dropLast, hu_in⟩ := by
                      apply WellMatchedWord.ext
                      rw [Context.ofCallRet_apply]; dsimp only; rw [hsp, ← hb_val]; simp
                    rw [hu_ab, ← f.map_apply]
      · have hwm : WellMatched V u' := hwm_inr (hu' ▸ .wrap hx hy hinner)
        cases x with
        | none => exact absurd hx (by simp [VPAlphabet.isCall_iff])
        | some sx =>
          cases sx with
          | inl b =>
            exfalso
            have : some (Sum.inl b) ∈ u'.reverse.map (some ∘ Sum.inr) := by rw [← hu']; simp
            simp at this
          | inr b =>
            cases y with
            | none => exact absurd hy (by simp [VPAlphabet.isRet_iff])
            | some sy =>
              cases sy with
              | inl a =>
                exfalso
                have : some (Sum.inl a) ∈ u'.reverse.map (some ∘ Sum.inr) := by rw [← hu']; simp
                simp at this
              | inr a =>
                have hb' : V.IsRet b :=
                  (revVPAlphabet_isCall V b).mp ((markedVPAlphabet_isCall_some _ _).mp hx)
                have ha' : V.IsCall a :=
                  (revVPAlphabet_isRet V a).mp ((markedVPAlphabet_isRet_some _ _).mp hy)
                cases hr : u'.reverse with
                | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hu'_ne
                | cons b' rest =>
                  rw [hr] at hu'
                  simp only [List.cons_append, List.nil_append, List.map_cons, Function.comp_apply,
                    List.cons.injEq] at hu'
                  obtain ⟨h1b, hrest⟩ := hu'
                  injection h1b with h2b; injection h2b with hb_eq; subst hb_eq
                  have hne : rest ≠ [] := by intro hemp; rw [hemp] at hrest; simp at hrest
                  have hsp : rest = rest.dropLast ++ [rest.getLast hne] :=
                    (List.dropLast_append_getLast hne).symm
                  rw [hsp, List.map_append, List.map_singleton] at hrest
                  have hlen := congrArg List.length hrest
                  simp only [List.length_append, List.length_singleton] at hlen
                  have ⟨hin_eq, ha_eq⟩ := List.append_inj hrest (by omega)
                  have ha_val : a = rest.getLast hne := by
                    have h1 := (List.cons.inj ha_eq).1
                    injection h1 with h2; injection h2
                  have hu'_sp : u' = [a] ++ rest.dropLast.reverse ++ [b] := by
                    have := congrArg List.reverse hr
                    rw [List.reverse_reverse, hsp, ← ha_val] at this
                    simpa [List.append_assoc] using this
                  refine ⟨hwm, ?_⟩
                  rw [hstep]
                  by_cases hdl : rest.dropLast = []
                  · have hin_nil : inner = [] := by rw [hin_eq, hdl]; rfl
                    rw [ih.1 hin_nil]
                    unfold keExtHom
                    rw [freeExtHomOfGenerators_callRet _ _
                      (some (Sum.inr b)) (some (Sum.inr a)) hx hy]
                    have hu'_ab : (⟨u', hwm⟩ : WellMatchedWord V) =
                        (Context.ofCallRet ha' hb').apply 1 := by
                      apply WellMatchedWord.ext
                      dsimp only; rw [Context.ofCallRet_apply, hu'_sp, hdl]; simp
                    rw [hu'_ab, ← f.map_apply, map_one]
                  · have hrev_ne : rest.dropLast.reverse ≠ [] := fun h =>
                      hdl (List.reverse_eq_nil_iff.mp h)
                    obtain ⟨hu_in, hval_in⟩ := ih.2.2.1 rest.dropLast.reverse hrev_ne
                      (by simpa using hin_eq)
                    rw [hval_in]
                    unfold keExtHom
                    rw [freeExtHomOfGenerators_callRet _ _
                      (some (Sum.inr b)) (some (Sum.inr a)) hx hy]
                    have hu'_ab : (⟨u', hwm⟩ : WellMatchedWord V) =
                        (Context.ofCallRet ha' hb').apply ⟨rest.dropLast.reverse, hu_in⟩ := by
                      apply WellMatchedWord.ext
                      dsimp only; rw [Context.ofCallRet_apply, hu'_sp]
                    rw [hu'_ab, ← f.map_apply]
      · cases u with
        | nil =>
          exfalso
          simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at huu'
          rw [huu'.1] at hx
          exact absurd hx (by simp [VPAlphabet.isCall_iff])
        | cons a u₁ =>
          have hu'_ne : u' ≠ [] := by
            intro hemp
            rw [hemp] at huu'
            have hl := congrArg List.getLast? huu'
            rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
              List.reverse_nil, List.map_nil, List.append_nil,
              List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at hl
            injection hl with hy_none
            rw [hy_none] at hy
            exact absurd hy (by simp [VPAlphabet.isRet_iff])
          cases u' with
          | nil => exact absurd rfl hu'_ne
          | cons a' u₁' =>
            simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              Function.comp_apply, List.reverse_cons, List.map_append, ← List.append_assoc,
              List.cons.injEq] at huu'
            obtain ⟨hx_eq, hrest⟩ := huu'
            subst hx_eq
            have haV : V.IsCall a := hx
            have hlen := congrArg List.length hrest
            simp only [List.length_append, List.length_map, List.length_singleton] at hlen
            have ⟨hin_eq, hy_eq⟩ := List.append_inj hrest
              (by simp only [List.length_append, List.length_map, List.length_singleton]; omega)
            have hy_val : y = some (Sum.inr a') := (List.cons.inj hy_eq).1
            subst hy_val
            have ha' : V.IsCall a' :=
              (revVPAlphabet_isRet V a').mp ((markedVPAlphabet_isRet_some _ _).mp hy)
            obtain ⟨S₀, hS₀_val, hS₀_spec⟩ := ih.2.2.2.1 u₁ u₁' hin_eq
            have hhd_in := hsplit_hd (by rw [← hin_eq]; exact hinner)
            let reachR := (extReachableR f).toFinset
            let rets := ((FinEnum.toList α).filter fun b => decide (V.IsRet b)).toFinset
            refine ⟨rets.biUnion fun b =>
              if hb : V.IsRet b then
                reachR.biUnion fun r =>
                  S₀.image fun p =>
                    (E.rightMulElem r * f.toFunO (Context.ofCallRet haV hb) * p.1,
                     E.rightMulElem r * f.toFunO (Context.ofCallRet ha' hb) * p.2)
              else ∅, ?_, ?_⟩
            · rw [hstep, hS₀_val]
              unfold keExtHom
              rw [freeExtHomOfGenerators_callRet _ _
                (some (Sum.inl a)) (some (Sum.inr a')) hx hy]
            · intro p
              simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_filter, rets, reachR]
              constructor
              · rintro ⟨b, ⟨_, _⟩, hp_mem⟩
                split_ifs at hp_mem with hb
                · simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
                    extReachableR_mem_iff] at hp_mem
                  obtain ⟨r, ⟨z, rfl⟩, p₀, hp₀, rfl⟩ := hp_mem
                  obtain ⟨v', h1', h2', hv1', hv2'⟩ := (hS₀_spec p₀).mp hp₀
                  have h1 : WellMatched V (a :: u₁ ++ (v' ++ [b] ++ z.val)) := by
                    have := WellMatched.append (WellMatched.wrap haV hb h1') z.prop
                    simpa [List.append_assoc] using this
                  have h2 : WellMatched V (a' :: u₁' ++ (v' ++ [b] ++ z.val)) := by
                    have := WellMatched.append (WellMatched.wrap ha' hb h2') z.prop
                    simpa [List.append_assoc] using this
                  refine ⟨v' ++ [b] ++ z.val, h1, h2, ?_, ?_⟩
                  · have hctx : (⟨a :: u₁, v' ++ [b] ++ z.val, h1⟩ : Context V) =
                        Context.ofRight z * Context.ofCallRet haV hb * ⟨u₁, v', h1'⟩ :=
                      Context.ext (by simp)
                        (by simp [List.append_assoc])
                    rw [hctx, map_mul, map_mul, f.map_rightMul, hv1']
                  · have hctx : (⟨a' :: u₁', v' ++ [b] ++ z.val, h2⟩ : Context V) =
                        Context.ofRight z * Context.ofCallRet ha' hb * ⟨u₁', v', h2'⟩ :=
                      Context.ext (by simp)
                        (by simp [List.append_assoc])
                    rw [hctx, map_mul, map_mul, f.map_rightMul, hv2']
                · simp at hp_mem
              · rintro ⟨v, h1, h2, hp1, hp2⟩
                obtain ⟨v', b, z, hv_sp, hb, h1', h2', hz⟩ :=
                  split_shared_return haV h1 hhd_in.2.1 hhd_in.2.2 hhd_in.1
                refine ⟨b, ⟨FinEnum.mem_toList b, decide_eq_true hb⟩, ?_⟩
                simp only [hb, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
                  extReachableR_mem_iff]
                refine ⟨f.toFunR ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩,
                  (f.toFunO ⟨u₁, v', h1'⟩, f.toFunO ⟨u₁', v', h2'⟩),
                  (hS₀_spec _).mpr ⟨v', h1', h2', rfl, rfl⟩, ?_⟩
                have hctx1 : (⟨a :: u₁, v, h1⟩ : Context V) =
                    Context.ofRight ⟨z, hz⟩ * Context.ofCallRet haV hb * ⟨u₁, v', h1'⟩ :=
                  Context.ext (by simp)
                    (by simp [hv_sp, List.append_assoc])
                have hctx2 : (⟨a' :: u₁', v, h2⟩ : Context V) =
                    Context.ofRight ⟨z, hz⟩ * Context.ofCallRet ha' hb * ⟨u₁', v', h2'⟩ :=
                  Context.ext (by simp)
                    (by simp [hv_sp, List.append_assoc])
                rw [hctx1, map_mul, map_mul, f.map_rightMul] at hp1
                rw [hctx2, map_mul, map_mul, f.map_rightMul] at hp2
                exact Prod.ext hp1 hp2
      · cases x with
        | none => exact absurd hx (by simp [VPAlphabet.isCall_iff])
        | some sx =>
          cases y with
          | none => exact absurd hy (by simp [VPAlphabet.isRet_iff])
          | some sy =>
            rw [hstep]
            cases sx with
            | inr b =>
              cases sy with
              | inl a =>
                unfold keExtHom
                rw [freeExtHomOfGenerators_callRet _ _
                  (some (Sum.inr b)) (some (Sum.inl a)) hx hy]
              | inr a =>
                have hop : ∀ m, (∀ r, m ≠ .one ∧ m ≠ .right r) →
                    ((keExtHom f).toFunO (Context.ofCallRet hx hy)).1 m = .bot := by
                  intro m hm
                  unfold keExtHom
                  rw [freeExtHomOfGenerators_callRet _ _
                    (some (Sum.inr b)) (some (Sum.inr a)) hx hy]
                  cases m with
                  | one => exact absurd rfl (hm 1).1
                  | right r => exact absurd rfl (hm r).2
                  | left _ | mid _ | bot => rfl
                apply hop
                rcases hclass inner with rfl | ⟨u, hu, heq⟩ | ⟨u', hu', heq⟩ |
                    ⟨u, u', heq⟩ | ⟨hn0, hn1, hn2, hn3⟩
                · exact absurd ⟨[a, b], by simp⟩ h2
                · obtain ⟨_, hval⟩ := ih.2.1 u hu heq; rw [hval]; intro _; simp
                · exact absurd ⟨a :: u' ++ [b], by
                    rw [heq]; simp [List.reverse_append, List.map_append]⟩ h2
                · obtain ⟨_, hval, _⟩ := ih.2.2.2.1 u u' heq; rw [hval]; intro _; simp
                · rw [ih.2.2.2.2 hn0 hn1 hn2 hn3]; intro _; simp
            | inl a =>
              cases sy with
              | inl b =>
                have hop : ∀ m, (∀ r, m ≠ .one ∧ m ≠ .left r) →
                    ((keExtHom f).toFunO (Context.ofCallRet hx hy)).1 m = .bot := by
                  intro m hm
                  unfold keExtHom
                  rw [freeExtHomOfGenerators_callRet _ _
                    (some (Sum.inl a)) (some (Sum.inl b)) hx hy]
                  cases m with
                  | one => exact absurd rfl (hm 1).1
                  | left r => exact absurd rfl (hm r).2
                  | right _ | mid _ | bot => rfl
                apply hop
                rcases hclass inner with rfl | ⟨u, hu, heq⟩ | ⟨u', hu', heq⟩ |
                    ⟨u, u', heq⟩ | ⟨hn0, hn1, hn2, hn3⟩
                · exact absurd ⟨[a, b], by simp⟩ h1
                · exact absurd ⟨a :: u ++ [b], by rw [heq]; simp [List.map_append]⟩ h1
                · obtain ⟨_, hval⟩ := ih.2.2.1 u' hu' heq; rw [hval]; intro _; simp
                · obtain ⟨_, hval, _⟩ := ih.2.2.2.1 u u' heq; rw [hval]; intro _; simp
                · rw [ih.2.2.2.2 hn0 hn1 hn2 hn3]; intro _; simp
              | inr a' =>
                have hop : ∀ m, (∀ S, m ≠ .mid S) →
                    ((keExtHom f).toFunO (Context.ofCallRet hx hy)).1 m = .bot := by
                  intro m hm
                  unfold keExtHom
                  rw [freeExtHomOfGenerators_callRet _ _
                    (some (Sum.inl a)) (some (Sum.inr a')) hx hy]
                  cases m with
                  | mid S => exact absurd rfl (hm S)
                  | one | left _ | right _ | bot => rfl
                apply hop
                rcases hclass inner with rfl | ⟨u, hu, heq⟩ | ⟨u', hu', heq⟩ |
                    ⟨u, u', heq⟩ | ⟨hn0, hn1, hn2, hn3⟩
                · rw [ih.1 rfl]; intro _; simp
                · obtain ⟨_, hval⟩ := ih.2.1 u hu heq; rw [hval]; intro _; simp
                · obtain ⟨_, hval⟩ := ih.2.2.1 u' hu' heq; rw [hval]; intro _; simp
                · exact absurd ⟨a :: u, a' :: u', by
                    rw [heq]; simp [List.reverse_cons, List.map_append, List.append_assoc]⟩ h3
                · rw [ih.2.2.2.2 hn0 hn1 hn2 hn3]; intro _; simp
    | @append x y hx hy ih1 ih2 =>
      have hmul : (keExtHom f).toFunR ⟨x ++ y, .append hx hy⟩ =
          (keExtHom f).toFunR ⟨x, hx⟩ * (keExtHom f).toFunR ⟨y, hy⟩ := by
        have hw : (⟨x ++ y, .append hx hy⟩ : WellMatchedWord _) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [hw, map_mul]
      by_cases hx0 : x = []
      · subst hx0
        have heq : (keExtHom f).toFunR ⟨[] ++ y, .append hx hy⟩ =
            (keExtHom f).toFunR ⟨y, hy⟩ := by
          rw [hmul, ih1.1 rfl, show KeMonoid.one = (1 : KeMonoid R E.O) from rfl, one_mul]
        simpa [heq] using ih2
      by_cases hy0 : y = []
      · subst hy0
        have heq : (keExtHom f).toFunR ⟨x ++ [], .append hx hy⟩ =
            (keExtHom f).toFunR ⟨x, hx⟩ := by
          rw [hmul, ih2.1 rfl, show KeMonoid.one = (1 : KeMonoid R E.O) from rfl, mul_one]
        simpa [heq] using ih1
      refine ⟨fun h => absurd (List.append_eq_nil_iff.mp h).1 hx0,
        fun u _ hu => ?_, fun u' _ hu' => ?_, fun u u' huu' => ?_, fun _ h1 h2 h3 => ?_⟩
      · have hwm : WellMatched V u := hwm_inl (hu ▸ .append hx hy)
        have hx_le : x.length ≤ u.length := by
          have := congrArg List.length hu; simp at this; omega
        have hsp : u = u.take x.length ++ u.drop x.length := (List.take_append_drop _ _).symm
        rw [hsp, List.map_append] at hu
        have ⟨h1, h2⟩ := List.append_inj hu (by simp [hx_le])
        have hu1_ne : u.take x.length ≠ [] := fun h => hx0 (by rw [h1, h]; rfl)
        have hu2_ne : u.drop x.length ≠ [] := fun h => hy0 (by rw [h2, h]; rfl)
        obtain ⟨hwx, hfx⟩ := ih1.2.1 _ hu1_ne h1
        obtain ⟨hwy, hfy⟩ := ih2.2.1 _ hu2_ne h2
        refine ⟨hwm, ?_⟩
        rw [hmul, hfx, hfy]
        have hword : (⟨u, hwm⟩ : WellMatchedWord V) =
            ⟨u.take x.length, hwx⟩ * ⟨u.drop x.length, hwy⟩ :=
          WellMatchedWord.ext hsp
        rw [hword, map_mul]; rfl
      · have hwm : WellMatched V u' := hwm_inr (hu' ▸ .append hx hy)
        have hx_le : x.length ≤ u'.length := by
          have := congrArg List.length hu'; simp at this; omega
        have hsp : u'.reverse = u'.reverse.take x.length ++ u'.reverse.drop x.length :=
          (List.take_append_drop _ _).symm
        rw [hsp, List.map_append] at hu'
        have ⟨h1, h2⟩ := List.append_inj hu' (by simp [hx_le])
        let r₁ := (u'.reverse.take x.length).reverse
        let r₂ := (u'.reverse.drop x.length).reverse
        have hr1_ne : r₁ ≠ [] := fun h => hx0 (by
          rw [h1, show u'.reverse.take x.length = r₁.reverse from (List.reverse_reverse _).symm, h]
          rfl)
        have hr2_ne : r₂ ≠ [] := fun h => hy0 (by
          rw [h2, show u'.reverse.drop x.length = r₂.reverse from (List.reverse_reverse _).symm, h]
          rfl)
        obtain ⟨hwx, hfx⟩ := ih1.2.2.1 r₁ hr1_ne (by simpa [r₁] using h1)
        obtain ⟨hwy, hfy⟩ := ih2.2.2.1 r₂ hr2_ne (by simpa [r₂] using h2)
        refine ⟨hwm, ?_⟩
        rw [hmul, hfx, hfy]
        have hu'_eq : u' = r₂ ++ r₁ := by
          have h := congrArg List.reverse hsp
          rw [List.reverse_reverse, List.reverse_append] at h
          exact h
        have hword : (⟨u', hwm⟩ : WellMatchedWord V) = ⟨r₂, hwy⟩ * ⟨r₁, hwx⟩ :=
          WellMatchedWord.ext hu'_eq
        rw [hword, map_mul]; rfl
      · by_cases hle : x.length ≤ u.length
        · have hx_eq : x = (u.take x.length).map (some ∘ Sum.inl) := by
            have h1 := congrArg (List.take x.length) huu'
            rw [List.take_left, List.append_assoc,
              List.take_append_of_le_length (by rw [List.length_map]; exact hle),
              ← List.map_take] at h1
            exact h1
          have hy_eq : y = (u.drop x.length).map (some ∘ Sum.inl) ++ [none] ++
              u'.reverse.map (some ∘ Sum.inr) := by
            have h1 : x ++ y = (u.take x.length).map (some ∘ Sum.inl) ++
                ((u.drop x.length).map (some ∘ Sum.inl) ++ [none] ++
                  u'.reverse.map (some ∘ Sum.inr)) := by
              rw [huu', ← List.append_assoc, ← List.append_assoc, ← List.map_append,
                List.take_append_drop]
            rw [← hx_eq] at h1
            exact List.append_cancel_left h1
          have hu1_ne : u.take x.length ≠ [] := fun h => hx0 (by rw [hx_eq, h]; rfl)
          obtain ⟨hw1, hfx⟩ := ih1.2.1 (u.take x.length) hu1_ne hx_eq
          obtain ⟨S₂, hfy, hS₂⟩ := ih2.2.2.2.1 (u.drop x.length) u' hy_eq
          refine ⟨S₂.image fun p => (E.leftMulElem (f.toFunR ⟨u.take x.length, hw1⟩) * p.1, p.2),
            by rw [hmul, hfx, hfy]; rfl, fun p => ?_⟩
          simp only [Finset.mem_image, hS₂]
          have hsp : u = u.take x.length ++ u.drop x.length := (List.take_append_drop _ _).symm
          constructor
          · rintro ⟨p₀, ⟨v, h1', h2', hv1, hv2⟩, rfl⟩
            have h1 : WellMatched V (u ++ v) := by
              rw [hsp, List.append_assoc]; exact .append hw1 h1'
            refine ⟨v, h1, h2', ?_, hv2⟩
            have hctx : (⟨u, v, h1⟩ : Context V) =
                Context.ofLeft ⟨u.take x.length, hw1⟩ * ⟨u.drop x.length, v, h1'⟩ :=
              Context.ext (by simp [← hsp]) (by simp)
            rw [hctx, map_mul, f.map_leftMul, hv1]
          · rintro ⟨v, h1, h2, hv1, hv2⟩
            have h1' : WellMatched V (u.drop x.length ++ v) :=
              (hwm_append_left hw1).mp (by rw [← List.append_assoc, ← hsp]; exact h1)
            refine ⟨(f.toFunO ⟨u.drop x.length, v, h1'⟩, f.toFunO ⟨u', v, h2⟩),
              ⟨v, h1', h2, rfl, rfl⟩, ?_⟩
            have hctx : (⟨u, v, h1⟩ : Context V) =
                Context.ofLeft ⟨u.take x.length, hw1⟩ * ⟨u.drop x.length, v, h1'⟩ :=
              Context.ext (by simp [← hsp]) (by simp)
            rw [hctx, map_mul, f.map_leftMul] at hv1
            exact Prod.ext hv1 hv2
        · have hgt : u.length + 1 ≤ x.length := by omega
          let k := x.length - (u.length + 1)
          have hk_le : k ≤ u'.reverse.length := by
            have := congrArg List.length huu'
            simp only [List.length_append, List.length_map, List.length_singleton,
              List.length_reverse] at this
            dsimp only [k]; rw [List.length_reverse]; omega
          let u₂' := (u'.reverse.take k).reverse
          let u₁' := (u'.reverse.drop k).reverse
          have hu'_sp : u' = u₁' ++ u₂' := by
            have h := congrArg List.reverse (List.take_append_drop k u'.reverse)
            rw [List.reverse_reverse, List.reverse_append] at h
            exact h.symm
          have hx_eq : x = u.map (some ∘ Sum.inl) ++ [none] ++
              u₂'.reverse.map (some ∘ Sum.inr) := by
            have h1 := congrArg (List.take x.length) huu'
            rw [List.take_left, List.take_append,
              List.take_of_length_le (by simp; omega)] at h1
            have hsub : x.length -
                (u.map (some ∘ (Sum.inl : α → α ⊕ α)) ++ [none]).length = k := by
              simp [k]
            rw [hsub, ← List.map_take] at h1
            simpa [u₂'] using h1
          have hy_eq : y = u₁'.reverse.map (some ∘ Sum.inr) := by
            have h1 : x ++ y = x ++ u₁'.reverse.map (some ∘ Sum.inr) := by
              rw [huu', hx_eq]
              conv_lhs => rw [hu'_sp]
              simp only [List.reverse_append, List.map_append, List.append_assoc]
            exact List.append_cancel_left h1
          have hu1'_ne : u₁' ≠ [] := fun h => hy0 (by rw [hy_eq, h]; rfl)
          obtain ⟨S₁, hfx, hS₁⟩ := ih1.2.2.2.1 u u₂' hx_eq
          obtain ⟨hw1, hfy⟩ := ih2.2.2.1 u₁' hu1'_ne hy_eq
          refine ⟨S₁.image fun p => (p.1, E.leftMulElem (f.toFunR ⟨u₁', hw1⟩) * p.2),
            by rw [hmul, hfx, hfy]; rfl, fun p => ?_⟩
          simp only [Finset.mem_image, hS₁]
          constructor
          · rintro ⟨p₀, ⟨v, h1', h2', hv1, hv2⟩, rfl⟩
            have h2 : WellMatched V (u' ++ v) := by
              rw [hu'_sp, List.append_assoc]; exact .append hw1 h2'
            refine ⟨v, h1', h2, hv1, ?_⟩
            have hctx : (⟨u', v, h2⟩ : Context V) =
                Context.ofLeft ⟨u₁', hw1⟩ * ⟨u₂', v, h2'⟩ :=
              Context.ext (by simp [← hu'_sp]) (by simp)
            rw [hctx, map_mul, f.map_leftMul, hv2]
          · rintro ⟨v, h1, h2, hv1, hv2⟩
            have h2' : WellMatched V (u₂' ++ v) :=
              (hwm_append_left hw1).mp (by rw [← List.append_assoc, ← hu'_sp]; exact h2)
            refine ⟨(f.toFunO ⟨u, v, h1⟩, f.toFunO ⟨u₂', v, h2'⟩),
              ⟨v, h1, h2', rfl, rfl⟩, ?_⟩
            have hctx : (⟨u', v, h2⟩ : Context V) =
                Context.ofLeft ⟨u₁', hw1⟩ * ⟨u₂', v, h2'⟩ :=
              Context.ext (by simp [← hu'_sp]) (by simp)
            rw [hctx, map_mul, f.map_leftMul] at hv2
            exact Prod.ext hv1 hv2
      · rcases hclass x with rfl | ⟨u₁, hu₁, hx1⟩ | ⟨u₁', hu₁', hx2⟩ |
            ⟨u₁, u₁', hx3⟩ | ⟨hxn0, hxn1, hxn2, hxn3⟩
        · exact absurd rfl hx0
        all_goals
          rcases hclass y with rfl | ⟨u₂, hu₂, hy1⟩ | ⟨u₂', hu₂', hy2⟩ |
              ⟨u₂, u₂', hy3⟩ | ⟨hyn0, hyn1, hyn2, hyn3⟩
          · exact absurd rfl hy0
        · exact absurd ⟨u₁ ++ u₂, by rw [hx1, hy1, List.map_append]⟩ h1
        · obtain ⟨_, hfx⟩ := ih1.2.1 u₁ hu₁ hx1
          obtain ⟨_, hfy⟩ := ih2.2.2.1 u₂' hu₂' hy2
          rw [hmul, hfx, hfy]; rfl
        · exact absurd ⟨u₁ ++ u₂, u₂', by
            rw [hx1, hy3, List.map_append]; simp [List.append_assoc]⟩ h3
        · obtain ⟨_, hfx⟩ := ih1.2.1 u₁ hu₁ hx1
          rw [hmul, hfx, ih2.2.2.2.2 hyn0 hyn1 hyn2 hyn3]; rfl
        · obtain ⟨_, hfx⟩ := ih1.2.2.1 u₁' hu₁' hx2
          obtain ⟨_, hfy⟩ := ih2.2.1 u₂ hu₂ hy1
          rw [hmul, hfx, hfy]; rfl
        · exact absurd ⟨u₂' ++ u₁', by
            rw [hx2, hy2, List.reverse_append, List.map_append]⟩ h2
        · obtain ⟨_, hfx⟩ := ih1.2.2.1 u₁' hu₁' hx2
          obtain ⟨_, hfy, _⟩ := ih2.2.2.2.1 u₂ u₂' hy3
          rw [hmul, hfx, hfy]; rfl
        · obtain ⟨_, hfx⟩ := ih1.2.2.1 u₁' hu₁' hx2
          rw [hmul, hfx, ih2.2.2.2.2 hyn0 hyn1 hyn2 hyn3]; rfl
        · obtain ⟨_, hfx, _⟩ := ih1.2.2.2.1 u₁ u₁' hx3
          obtain ⟨_, hfy⟩ := ih2.2.1 u₂ hu₂ hy1
          rw [hmul, hfx, hfy]; rfl
        · exact absurd ⟨u₁, u₂' ++ u₁', by
            rw [hx3, hy2, List.reverse_append, List.map_append, List.append_assoc]⟩ h3
        · obtain ⟨_, hfx, _⟩ := ih1.2.2.2.1 u₁ u₁' hx3
          obtain ⟨_, hfy, _⟩ := ih2.2.2.2.1 u₂ u₂' hy3
          rw [hmul, hfx, hfy]; rfl
        · obtain ⟨_, hfx, _⟩ := ih1.2.2.2.1 u₁ u₁' hx3
          rw [hmul, hfx, ih2.2.2.2.2 hyn0 hyn1 hyn2 hyn3]; rfl
        · rw [hmul, ih1.2.2.2.2 hxn0 hxn1 hxn2 hxn3]
          obtain ⟨_, hfy⟩ := ih2.2.1 u₂ hu₂ hy1
          rw [hfy]; rfl
        · rw [hmul, ih1.2.2.2.2 hxn0 hxn1 hxn2 hxn3]
          obtain ⟨_, hfy⟩ := ih2.2.2.1 u₂' hu₂' hy2
          rw [hfy]; rfl
        · rw [hmul, ih1.2.2.2.2 hxn0 hxn1 hxn2 hxn3]
          obtain ⟨_, hfy, _⟩ := ih2.2.2.2.1 u₂ u₂' hy3
          rw [hfy]; rfl
        · rw [hmul, ih1.2.2.2.2 hxn0 hxn1 hxn2 hxn3, ih2.2.2.2.2 hyn0 hyn1 hyn2 hyn3]; rfl
  exact hmain w.prop

/-- Computable DVPA recognizing $K_e = \{u \# \overline{u'} \mid \exists v,\; uv, u'v \in
\Sigma^\triangle,\; \psi(\mathrm{ext}_{u,v}) = \psi(\mathrm{ext}_{u',v}) = e\}$ (Lemma
`lemma Ke`). -/
def dvpaKe {α R : Type} [FinEnum α] [Monoid R] [FinEnum R] [DecidableEq R]
    {V : VPAlphabet α} {E : ExtAlgebra R} [DecidableEq E.O]
    (f : FreeExtHom V E) (e : E.O) :
    DVPA (markedVPAlphabet (doubleVPAlphabet V))
      (KeMonoid R E.O) (Option (KeMonoid R E.O × Option (α ⊕ α))) :=
  extAlgebraToDVPA (keExtHom f) (fun m =>
    match m with
    | .mid S => decide ((e, e) ∈ S)
    | _ => false)

/-- Helper: if `u ++ v ∈ Σ^△` and `u' ++ v ∈ Σ^△`, then `u.map inl ++ u'.reverse.map inr` is
well-matched in `doubleVPAlphabet V`. -/
private theorem wellMatched_double_contexts {α : Type*} {V : VPAlphabet α} {u u' v : List α}
    (h1 : WellMatched V (u ++ v)) (h2 : WellMatched V (u' ++ v)) :
    WellMatched (doubleVPAlphabet V) (u.map Sum.inl ++ u'.reverse.map Sum.inr) := by
  have hhd_inl : ∀ x : List α, heightDelta (doubleVPAlphabet V) (x.map Sum.inl) =
      heightDelta V x := fun x => by
    induction x with
    | nil => simp [WellMatched.nil.heightDelta_eq_zero]
    | cons a x ih => simp [heightDelta_cons, ih]; rfl
  have hhd_inr : ∀ x : List α, heightDelta (doubleVPAlphabet V) (x.map Sum.inr) =
      heightDelta (revVPAlphabet V) x := fun x => by
    induction x with
    | nil => simp [WellMatched.nil.heightDelta_eq_zero]
    | cons a x ih => simp [heightDelta_cons, ih]; rfl
  have hd1 := h1.heightDelta_eq_zero; have hd2 := h2.heightDelta_eq_zero
  rw [heightDelta_append] at hd1 hd2
  rw [wellMatched_iff_heightDelta]
  refine ⟨by rw [heightDelta_append, hhd_inl, hhd_inr, heightDelta_revVPAlphabet]; omega,
    fun p q hpq => ?_⟩
  by_cases hle : p.length ≤ u.length
  · have hp : p = (u.take p.length).map Sum.inl := by
      have h := congrArg (List.take p.length) hpq
      rw [List.take_left, List.take_append_of_le_length (by rw [List.length_map]; exact hle),
        ← List.map_take] at h
      exact h.symm
    rw [hp, hhd_inl]
    exact h1.prefix_heightDelta_nonneg (u.take p.length) (u.drop p.length ++ v)
      (by rw [← List.append_assoc, List.take_append_drop])
  · let k := p.length - u.length
    have hp : p = u.map Sum.inl ++ (u'.reverse.take k).map Sum.inr := by
      have h := congrArg (List.take p.length) hpq
      rw [List.take_left, List.take_append, List.take_of_length_le (by simp; omega),
        List.length_map, ← List.map_take] at h
      exact h.symm
    rw [hp, heightDelta_append, hhd_inl, hhd_inr,
      show u'.reverse.take k = (u'.reverse.take k).reverse.reverse from
        (List.reverse_reverse _).symm, heightDelta_revVPAlphabet]
    have hu'_sp : u' = (u'.reverse.drop k).reverse ++ (u'.reverse.take k).reverse := by
      have h := congrArg List.reverse (List.take_append_drop k u'.reverse)
      rw [List.reverse_reverse, List.reverse_append] at h
      exact h.symm
    have hdu' : heightDelta V u' =
        heightDelta V (u'.reverse.drop k).reverse +
          heightDelta V (u'.reverse.take k).reverse := by
      conv_lhs => rw [hu'_sp]; rw [heightDelta_append]
    have hnn := h2.prefix_heightDelta_nonneg (u'.reverse.drop k).reverse
      ((u'.reverse.take k).reverse ++ v) (by rw [← List.append_assoc, ← hu'_sp])
    omega

/-- Exact language characterization of `dvpaKe f e` (Lemma `lemma Ke`). -/
theorem dvpaKe_language {α R : Type} [FinEnum α] [Monoid R] [FinEnum R] [DecidableEq R]
    {V : VPAlphabet α} {E : ExtAlgebra R} [DecidableEq E.O]
    (f : FreeExtHom V E) (e : E.O) (w : List (Option (α ⊕ α))) :
    w ∈ (dvpaKe f e).language ↔
      ∃ u u' : List α,
        w = u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr) ∧
        ∃ (v : List α) (h1 : WellMatched V (u ++ v)) (h2 : WellMatched V (u' ++ v)),
          f.toFunO ⟨u, v, h1⟩ = e ∧ f.toFunO ⟨u', v, h2⟩ = e := by
  unfold dvpaKe
  rw [extAlgebraToDVPA_language]
  change (∃ hw : WellMatched (markedVPAlphabet (doubleVPAlphabet V)) w,
    (match (keExtHom f).toFunR ⟨w, hw⟩ with
     | .mid S => decide ((e, e) ∈ S)
     | _ => false) = true) ↔ _
  constructor
  · rintro ⟨hwm, hacc⟩
    have hke := keExtHom_apply f ⟨w, hwm⟩
    by_cases h0 : w = []
    · rw [hke.1 h0] at hacc; cases hacc
    by_cases h1 : ∃ u : List α, w = u.map (some ∘ Sum.inl)
    · obtain ⟨u, rfl⟩ := h1
      obtain ⟨_, hval⟩ := hke.2.1 u (fun hu => h0 (by simp [hu])) rfl
      rw [hval] at hacc; cases hacc
    by_cases h2 : ∃ u' : List α, w = u'.reverse.map (some ∘ Sum.inr)
    · obtain ⟨u', rfl⟩ := h2
      obtain ⟨_, hval⟩ := hke.2.2.1 u' (fun hu => h0 (by simp [hu])) rfl
      rw [hval] at hacc; cases hacc
    by_cases h3 : ∃ u u' : List α,
        w = u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr)
    · obtain ⟨u, u', rfl⟩ := h3
      obtain ⟨S, hval, hS⟩ := hke.2.2.2.1 u u' rfl
      rw [hval] at hacc
      simp only [decide_eq_true_eq] at hacc
      obtain ⟨v, h1', h2', hv1, hv2⟩ := (hS (e, e)).mp hacc
      exact ⟨u, u', rfl, v, h1', h2', hv1, hv2⟩
    · rw [hke.2.2.2.2 h0 h1 h2 h3] at hacc; cases hacc
  · rintro ⟨u, u', rfl, v, h1, h2, hv1, hv2⟩
    let c : Context (doubleVPAlphabet V) :=
      ⟨u.map Sum.inl, u'.reverse.map Sum.inr, wellMatched_double_contexts h1 h2⟩
    have hwm_c : WellMatched (markedVPAlphabet (doubleVPAlphabet V))
        (c.left.map some ++ [none] ++ c.right.map some) := by
      have hmap : ∀ x : List (α ⊕ α), WellMatched (doubleVPAlphabet V) x →
          WellMatched (markedVPAlphabet (doubleVPAlphabet V)) (x.map some) := fun x hx => by
        induction hx with
        | nil => exact .nil
        | int hc => exact .int (V := markedVPAlphabet (doubleVPAlphabet V)) (c := some _) hc
        | wrap ha hb _ ih =>
          simpa [List.map_append] using
            WellMatched.wrap (V := markedVPAlphabet (doubleVPAlphabet V))
              (a := some _) (b := some _) ha hb ih
        | append _ _ ih1 ih2 => rw [List.map_append]; exact .append ih1 ih2
      have hctx : WellMatched (markedVPAlphabet (doubleVPAlphabet V))
          ((c.apply ⟨[], .nil⟩).val.map some) := hmap _ (c.apply ⟨[], .nil⟩).prop
      have hctx' : WellMatched (markedVPAlphabet (doubleVPAlphabet V))
          (c.left.map some ++ c.right.map some) := by simpa [Context.apply_val] using hctx
      have hnone : WellMatched (markedVPAlphabet (doubleVPAlphabet V)) [none] :=
        .int (V := markedVPAlphabet (doubleVPAlphabet V)) (c := none) rfl
      simpa [Context.apply_val] using ((⟨c.left.map some, c.right.map some, hctx'⟩ :
        Context (markedVPAlphabet (doubleVPAlphabet V))).apply ⟨[none], hnone⟩).prop
    have hwm : WellMatched (markedVPAlphabet (doubleVPAlphabet V))
        (u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr)) := by
      simpa [c, List.map_map] using hwm_c
    refine ⟨hwm, ?_⟩
    obtain ⟨S, hval, hS⟩ := (keExtHom_apply f ⟨_, hwm⟩).2.2.2.1 u u' rfl
    rw [hval]
    exact decide_eq_true ((hS (e, e)).mpr ⟨v, h1, h2, hv1, hv2⟩)

/-- Computable DVPA recognizing $K_{e \uparrow}$ (contexts with strictly positive height delta). -/
def dvpaKeUp {α R : Type} [FinEnum α] [Monoid R] [FinEnum R] [DecidableEq R]
    {V : VPAlphabet α} {E : ExtAlgebra R} [DecidableEq E.O]
    (f : FreeExtHom V E) (e : E.O) :
    DVPA (markedVPAlphabet (doubleVPAlphabet V))
      (KeMonoid R E.O × Option Bool) (Option (KeMonoid R E.O × Option (α ⊕ α)) × Bool) :=
  dvpaInter (dvpaKe f e) (dvpaDeltaPos (doubleVPAlphabet V))

/-- Exact language characterization of `dvpaKeUp f e`. -/
theorem dvpaKeUp_language {α R : Type} [FinEnum α] [Monoid R] [FinEnum R] [DecidableEq R]
    {V : VPAlphabet α} {E : ExtAlgebra R} [DecidableEq E.O]
    (f : FreeExtHom V E) (e : E.O) (w : List (Option (α ⊕ α))) :
    w ∈ (dvpaKeUp f e).language ↔
      ∃ u u' : List α,
        w = u.map (some ∘ Sum.inl) ++ [none] ++ u'.reverse.map (some ∘ Sum.inr) ∧
        0 < heightDelta V u ∧
        ∃ (v : List α) (h1 : WellMatched V (u ++ v)) (h2 : WellMatched V (u' ++ v)),
          f.toFunO ⟨u, v, h1⟩ = e ∧ f.toFunO ⟨u', v, h2⟩ = e := by
  unfold dvpaKeUp
  rw [dvpaInter_language, dvpaKe_language]
  have hhd_inl : ∀ u : List α, heightDelta (doubleVPAlphabet V) (u.map Sum.inl) =
      heightDelta V u := fun u => by
    induction u with
    | nil => simp [WellMatched.nil.heightDelta_eq_zero]
    | cons a u ih => simp [heightDelta_cons, ih]; rfl
  constructor
  · rintro ⟨⟨u, u', rfl, v, h1, h2, hv1, hv2⟩, hpos⟩
    let c : Context (doubleVPAlphabet V) :=
      ⟨u.map Sum.inl, u'.reverse.map Sum.inr, wellMatched_double_contexts h1 h2⟩
    have hpos' : c.left.map some ++ [none] ++ c.right.map some ∈
        (dvpaDeltaPos (doubleVPAlphabet V)).language := by
      simpa [c, List.map_map] using hpos
    rw [dvpaDeltaPos_mem_iff, Context.delta_eq] at hpos'
    change 0 < heightDelta (doubleVPAlphabet V) (u.map Sum.inl) at hpos'
    rw [hhd_inl] at hpos'
    exact ⟨u, u', rfl, hpos', v, h1, h2, hv1, hv2⟩
  · rintro ⟨u, u', rfl, hpos, v, h1, h2, hv1, hv2⟩
    refine ⟨⟨u, u', rfl, v, h1, h2, hv1, hv2⟩, ?_⟩
    let c : Context (doubleVPAlphabet V) :=
      ⟨u.map Sum.inl, u'.reverse.map Sum.inr, wellMatched_double_contexts h1 h2⟩
    have hpos' : c.left.map some ++ [none] ++ c.right.map some ∈
        (dvpaDeltaPos (doubleVPAlphabet V)).language := by
      rw [dvpaDeltaPos_mem_iff, Context.delta_eq]
      change 0 < heightDelta (doubleVPAlphabet V) (u.map Sum.inl)
      rwa [hhd_inl]
    simpa [c, List.map_map] using hpos'

/-! ### Proposition `prop weakly length effectivity`: decidability of weak length-synchronicity -/

/-- Proposition `prop weakly length effectivity` (Point 2(c) of Proposition `prop effectivity`):
computable decision procedure for $F$-weak-length-synchronicity of a finite $\mathrm{Ext}$-algebra
morphism `f`. Checks BOTH $P(K_{e \uparrow}) \subseteq \{(k,k)\}$ (matching right parts force
equal left lengths) AND the mirror dual $P(K'_{e \uparrow}) \subseteq \{(k,k)\}$ (matching left
parts force equal right lengths). -/
def decideWeaklyLengthSynchronous {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (Fb : R → Bool) : Bool :=
  let feQ : FinEnum (KeMonoid R E.O × Option Bool) :=
    @FinEnum.prod (KeMonoid R E.O) (Option Bool) _ (@finEnumOption Bool finEnumBool)
  let feΓ : FinEnum (Option (KeMonoid R E.O × Option (α ⊕ α)) × Bool) :=
    @FinEnum.prod (Option (KeMonoid R E.O × Option (α ⊕ α))) Bool
      (@finEnumOption (KeMonoid R E.O × Option (α ⊕ α))
        (@FinEnum.prod (KeMonoid R E.O) (Option (α ⊕ α)) _ finEnumOption))
      finEnumBool
  let feQRev : FinEnum (KeMonoid (RevMonoid R) (revExtAlgebra E).O × Option Bool) :=
    @FinEnum.prod (KeMonoid (RevMonoid R) (revExtAlgebra E).O) (Option Bool) _
      (@finEnumOption Bool finEnumBool)
  let feΓRev : FinEnum (Option (KeMonoid (RevMonoid R) (revExtAlgebra E).O ×
      Option (α ⊕ α)) × Bool) :=
    @FinEnum.prod (Option (KeMonoid (RevMonoid R) (revExtAlgebra E).O × Option (α ⊕ α))) Bool
      (@finEnumOption (KeMonoid (RevMonoid R) (revExtAlgebra E).O × Option (α ⊕ α))
        (@FinEnum.prod (KeMonoid (RevMonoid R) (revExtAlgebra E).O) (Option (α ⊕ α)) _
          finEnumOption))
      finEnumBool
  (FinEnum.toList E.O).all fun e =>
    if isReachableOBool E Fb e && decide (e * e = e) then
      let rep1 := @dvpaMarkedParikhRep (α ⊕ α) (KeMonoid R E.O × Option Bool)
        (Option (KeMonoid R E.O × Option (α ⊕ α)) × Bool) _ feQ feΓ
        inferInstance inferInstance (doubleVPAlphabet V) (dvpaKeUp f e)
      let rep2 := @dvpaMarkedParikhRep (α ⊕ α)
        (KeMonoid (RevMonoid R) (revExtAlgebra E).O × Option Bool)
        (Option (KeMonoid (RevMonoid R) (revExtAlgebra E).O × Option (α ⊕ α)) × Bool)
        _ feQRev feΓRev inferInstance inferInstance
        (doubleVPAlphabet (revVPAlphabet V)) (dvpaKeUp (revFreeExtHom f) (revOpElem e))
      (!decideExistsNeq2 rep1) && (!decideExistsNeq2 rep2)
    else true

/-- Helper characterizing the 2-coordinate Parikh image of `dvpaKeUp f e`. -/
private theorem dvpaKeUp_parikh_spec {α R : Type} [FinEnum α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O)
    (feQ : FinEnum (KeMonoid R E.O × Option Bool))
    (feΓ : FinEnum (Option (KeMonoid R E.O × Option (α ⊕ α)) × Bool))
    (decQ : DecidableEq (KeMonoid R E.O × Option Bool))
    (decΓ : DecidableEq (Option (KeMonoid R E.O × Option (α ⊕ α)) × Bool))
    (p : Fin 2 → ℕ) :
    p ∈ (@dvpaMarkedParikhRep (α ⊕ α) (KeMonoid R E.O × Option Bool)
      (Option (KeMonoid R E.O × Option (α ⊕ α)) × Bool) _ feQ feΓ decQ decΓ
      (doubleVPAlphabet V) (dvpaKeUp f e)).toSet ↔
      ∃ c₁ c₂ : Context V, f.toFunO c₁ = e ∧ f.toFunO c₂ = e ∧
        0 < c₁.delta ∧ c₁.right = c₂.right ∧
        c₁.left.length = p 0 ∧ c₂.left.length = p 1 := by
  have hsp := @dvpaMarkedParikhRep_spec (α ⊕ α) (KeMonoid R E.O × Option Bool)
    (Option (KeMonoid R E.O × Option (α ⊕ α)) × Bool) _ feQ decQ feΓ decΓ
    (doubleVPAlphabet V) (dvpaKeUp f e)
  rw [hsp]
  simp only [Set.mem_ofPred_eq, dvpaKeUp_language]
  constructor
  · rintro ⟨x, y, ⟨u, u', heq, hpos, v, h1, h2, hv1, hv2⟩, hxlen, hylen⟩
    have hlen_x : x.length = u.length := by
      by_contra hne
      wlog hlt : x.length < u.length generalizing x y u u'
      · have hgt : u.length < x.length := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
        have hget := congrArg (fun l => l[u.length]?) heq
        have hl : (x.map some ++ [none] ++ y.map some)[u.length]? =
            some (some x[u.length]) := by
          rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
            List.getElem?_eq_getElem hgt]; rfl
        have hr : (u.map (some ∘ Sum.inl) ++ [none] ++
            u'.reverse.map (some ∘ Sum.inr))[u.length]? = some none := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
        rw [hl, hr] at hget; cases hget
      have hget := congrArg (fun l => l[x.length]?) heq
      have hl : (x.map some ++ [none] ++ y.map some)[x.length]? = some none := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
      have hr : (u.map (some ∘ Sum.inl) ++ [none] ++
          u'.reverse.map (some ∘ Sum.inr))[x.length]? =
          some (some (Sum.inl u[x.length])) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt]; rfl
      rw [hl, hr] at hget; cases hget
    have hlen_y : y.length = u'.length := by
      have := congrArg List.length heq
      simp only [List.length_append, List.length_map, List.length_singleton,
        List.length_reverse] at this
      omega
    exact ⟨⟨u, v, h1⟩, ⟨u', v, h2⟩, hv1, hv2, by rw [Context.delta_eq]; exact hpos, rfl,
      by dsimp only; omega, by dsimp only; omega⟩
  · rintro ⟨c₁, c₂, h1, h2, hpos, hright, hl1, hl2⟩
    refine ⟨c₁.left.map Sum.inl, c₂.left.reverse.map Sum.inr, ?_,
      by simp [hl1], by simp [hl2]⟩
    refine ⟨c₁.left, c₂.left, by simp [List.map_map], by rwa [← Context.delta_eq], c₁.right,
      c₁.wellMatched, hright ▸ c₂.wellMatched, h1, ?_⟩
    have hc2 : (⟨c₂.left, c₁.right, hright ▸ c₂.wellMatched⟩ : Context V) = c₂ :=
      Context.ext rfl hright
    rwa [hc2]

/-- Soundness and completeness of `decideWeaklyLengthSynchronous` (Proposition
`prop weakly length effectivity`). -/
theorem decideWeaklyLengthSynchronous_iff {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (Fb : R → Bool) :
    decideWeaklyLengthSynchronous f Fb = true ↔
      IsWeaklyLengthSynchronousHom f { r | Fb r = true } := by
  have hnot_neq : ∀ S : SemilinearRep 2,
      (!decideExistsNeq2 S) = true ↔ ∀ p ∈ S.toSet, p 0 = p 1 := by
    intro S
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decideExistsNeq2_iff]
    push Not; rfl
  let feQ : FinEnum (KeMonoid R E.O × Option Bool) :=
    @FinEnum.prod (KeMonoid R E.O) (Option Bool) _ (@finEnumOption Bool finEnumBool)
  let feΓ : FinEnum (Option (KeMonoid R E.O × Option (α ⊕ α)) × Bool) :=
    @FinEnum.prod (Option (KeMonoid R E.O × Option (α ⊕ α))) Bool
      (@finEnumOption (KeMonoid R E.O × Option (α ⊕ α))
        (@FinEnum.prod (KeMonoid R E.O) (Option (α ⊕ α)) _ finEnumOption))
      finEnumBool
  let feQRev : FinEnum (KeMonoid (RevMonoid R) (revExtAlgebra E).O × Option Bool) :=
    @FinEnum.prod (KeMonoid (RevMonoid R) (revExtAlgebra E).O) (Option Bool) _
      (@finEnumOption Bool finEnumBool)
  let feΓRev : FinEnum (Option (KeMonoid (RevMonoid R) (revExtAlgebra E).O ×
      Option (α ⊕ α)) × Bool) :=
    @FinEnum.prod (Option (KeMonoid (RevMonoid R) (revExtAlgebra E).O × Option (α ⊕ α))) Bool
      (@finEnumOption (KeMonoid (RevMonoid R) (revExtAlgebra E).O × Option (α ⊕ α))
        (@FinEnum.prod (KeMonoid (RevMonoid R) (revExtAlgebra E).O) (Option (α ⊕ α)) _
          finEnumOption))
      finEnumBool
  unfold decideWeaklyLengthSynchronous
  simp only [List.all_eq_true]
  constructor
  · intro hall e hreach hidem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    have he := hall e (FinEnum.mem_toList e)
    have hcond : (isReachableOBool E Fb e && decide (e * e = e)) = true := by
      simp [isReachableOBool_iff, hreach, hidem]
    simp only [hcond, ↓reduceIte, Bool.and_eq_true, hnot_neq] at he
    obtain ⟨hdiag1, hdiag2⟩ := he
    constructor
    · intro hleft
      have hmem := (dvpaKeUp_parikh_spec (revFreeExtHom f) (revOpElem e) feQRev feΓRev
        inferInstance inferInstance ![c₁.right.length, c₂.right.length]).mpr
          ⟨c₁.rev, c₂.rev, revFreeExtHom_toFunO f c₁ ▸ congrArg revOpElem hc₁,
           revFreeExtHom_toFunO f c₂ ▸ congrArg revOpElem hc₂,
           by rw [Context.rev_delta]; exact hd₁,
           by simp [hleft],
           by simp, by simp⟩
      exact hdiag2 _ hmem
    · intro hright
      have hmem := (dvpaKeUp_parikh_spec f e feQ feΓ inferInstance inferInstance
        ![c₁.left.length, c₂.left.length]).mpr
          ⟨c₁, c₂, hc₁, hc₂, hd₁, hright, rfl, rfl⟩
      exact hdiag1 _ hmem
  · intro hwls e _
    by_cases hcond : (isReachableOBool E Fb e && decide (e * e = e)) = true
    · simp only [hcond, ↓reduceIte, Bool.and_eq_true, hnot_neq]
      simp only [Bool.and_eq_true, decide_eq_true_eq, isReachableOBool_iff] at hcond
      obtain ⟨hreach, hidem⟩ := hcond
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · obtain ⟨c₁, c₂, hc₁, hc₂, hd₁, hright, hl1, hl2⟩ :=
          (dvpaKeUp_parikh_spec f e feQ feΓ inferInstance inferInstance p).mp hp
        have hd₂ : 0 < c₂.delta := by
          have h1 := c₁.wellMatched.heightDelta_eq_zero
          have h2 := c₂.wellMatched.heightDelta_eq_zero
          rw [heightDelta_append] at h1 h2
          rw [Context.delta_eq] at hd₁ ⊢
          rw [← hright] at h2; omega
        have hlen := (hwls e hreach hidem c₁ hc₁ c₂ hc₂ hd₁ hd₂).2 hright
        omega
      · obtain ⟨d₁, d₂, hd₁_eq, hd₂_eq, hd₁_pos, hright, hl1, hl2⟩ :=
          (dvpaKeUp_parikh_spec (revFreeExtHom f) (revOpElem e) feQRev feΓRev
            inferInstance inferInstance p).mp hp
        let c₁ : Context V := ⟨d₁.right.reverse, d₁.left.reverse, by
          rw [← wellMatched_reverse_iff, List.reverse_append, List.reverse_reverse,
            List.reverse_reverse]
          exact d₁.wellMatched⟩
        let c₂ : Context V := ⟨d₂.right.reverse, d₂.left.reverse, by
          rw [← wellMatched_reverse_iff, List.reverse_append, List.reverse_reverse,
            List.reverse_reverse]
          exact d₂.wellMatched⟩
        have hc1_rev : c₁.rev = d₁ := Context.ext (by simp [c₁])
          (by simp [c₁])
        have hc2_rev : c₂.rev = d₂ := Context.ext (by simp [c₂])
          (by simp [c₂])
        have hfc₁ : f.toFunO c₁ = e := revOpElem_injective (by
          rw [← revFreeExtHom_toFunO, hc1_rev, hd₁_eq])
        have hfc₂ : f.toFunO c₂ = e := revOpElem_injective (by
          rw [← revFreeExtHom_toFunO, hc2_rev, hd₂_eq])
        have hleft : c₁.left = c₂.left := by simp [c₁, c₂, hright]
        have hpos₁ : 0 < c₁.delta := by rw [← Context.rev_delta, hc1_rev]; exact hd₁_pos
        have hpos₂ : 0 < c₂.delta := by
          rw [Context.delta_eq] at hpos₁ ⊢; rw [← hleft]; exact hpos₁
        have hlen := (hwls e hreach hidem c₁ hfc₁ c₂ hfc₂ hpos₁ hpos₂).1 hleft
        simp only [c₁, c₂, List.length_reverse] at hlen
        omega
    · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]

/-! ### Proposition `prop effectivity`: unified effectivity packaging -/

/-- Proposition `prop effectivity` (`longversion.tex:3256`): unified packaging of Points 2(a)–(c)
(decidability of quasi-aperiodicity, $F$-length-synchronicity, and $F$-weak-length-synchronicity;
Point 1 is provided by `computedSyntactic_iso` in `SyntacticEffectivity.lean`). -/
theorem prop_effectivity {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (Fb : R → Bool) :
    ((decideQuasiAperiodic f = none ↔ IsQuasiAperiodicExtHom f) ∧
     (∀ k l, decideQuasiAperiodic f = some (k, l) →
        ¬ IsAperiodicSubset (f.toFunO '' contextOfLengths V k l))) ∧
    ((decideLengthSynchronous f Fb = none ↔ IsLengthSynchronousHom f { r | Fb r = true }) ∧
     (∀ k l k' l', decideLengthSynchronous f Fb = some (k, l, k', l') →
        0 < k ∧ 0 < l ∧ 0 < k' ∧ 0 < l' ∧ k * l' ≠ k' * l ∧
        ∃ e : E.O, IsReachableO E { r | Fb r = true } e ∧ e * e = e ∧
          ∃ c₁ c₂ : Context V, f.toFunO c₁ = e ∧ f.toFunO c₂ = e ∧
            0 < c₁.delta ∧ 0 < c₂.delta ∧
            c₁.left.length = k ∧ c₁.right.length = l ∧
            c₂.left.length = k' ∧ c₂.right.length = l')) ∧
    (decideWeaklyLengthSynchronous f Fb = true ↔
      IsWeaklyLengthSynchronousHom f { r | Fb r = true }) :=
  ⟨decideQuasiAperiodic_spec f, decideLengthSynchronous_spec f Fb,
    decideWeaklyLengthSynchronous_iff f Fb⟩

end Papers.arxiv_2302_13116
