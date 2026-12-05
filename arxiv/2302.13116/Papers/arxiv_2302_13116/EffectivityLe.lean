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

public import Papers.arxiv_2302_13116.SyntacticEffectivity
public import Papers.arxiv_2302_13116.QuasiAperiodic
public import Papers.arxiv_2302_13116.Synchronicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Context-Preimage Languages, Quasi-Aperiodicity, and Length-Synchronicity

This module formalizes the middle part of Section 6 of *"The $\mathsf{AC}^0$-Complexity Of Visibly
Pushdown Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

* Lemma `lemma Le` (`longversion.tex:7156`): effective finite $\mathrm{Ext}$-algebra and DVPA
  recognizing $L_e = \{u \# v \mid uv \in \Sigma^\triangle, \psi(\mathrm{ext}_{u,v}) = e\}$ and
  $L_{e \uparrow} = \{u \# v \in L_e \mid \Delta(u) > 0\}$.
* Proposition `prop quasi` (`longversion.tex:7141` / Point 2(a) of Proposition `prop effectivity`):
  effective decidability of quasi-aperiodicity with witness $(k, l) \in \mathbb{N}^2$.
* Proposition `prop length effectivity` (`longversion.tex:7412` / Point 2(b) of Proposition
  `prop effectivity`): effective decidability of $F$-length-synchronicity with witness
  $(k, l, k', l') \in \mathbb{N}_{>0}^4$.

## Main definitions

* `extReachableR`: computable list of reachable elements $\varphi(\Sigma^\triangle) \subseteq R$
* `LeMonoid`, `leExtAlgebra`, `leExtHom`, `dvpaLe`, `dvpaDeltaPos`, `dvpaLeUp`
* `isNontrivialGroupFinset`, `decideQuasiAperiodic`
* `isReachableOBool`, `decideLengthSynchronous`

## Main results

* `dvpaLe_language`, `dvpaLeUp_language`: Lemma `lemma Le`
* `decideQuasiAperiodic_spec`: Proposition `prop quasi`
* `decideLengthSynchronous_spec`: Proposition `prop length effectivity`
-/

public section

namespace Papers.arxiv_2302_13116

/-! ### Computable reachable monoid image $\varphi(\Sigma^\triangle)$ -/

/-- Computable list of all elements of `R` reachable by `f.toFunR : WellMatchedWord V →* R`. -/
def extReachableR {α R : Type} [FinEnum α] [Monoid R] [FinEnum R] [DecidableEq R]
    {V : VPAlphabet α} {E : ExtAlgebra R} (f : FreeExtHom V E) : List R :=
  let allα := FinEnum.toList α
  let intElems : List R :=
    allα.filterMap fun c =>
      if hc : V.IsInt c then some (f.toFunR ⟨[c], .int hc⟩) else none
  let callRetOps : List E.O :=
    allα.flatMap fun a =>
      if ha : V.IsCall a then
        allα.filterMap fun b =>
          if hb : V.IsRet b then some (f.toFunO (Context.ofCallRet ha hb)) else none
      else []
  let init : List R := ((1 : R) :: intElems).dedup
  let step : List R → List R := fun cur =>
    (cur.flatMap fun r₁ => cur.map fun r₂ => r₁ * r₂) ++
    (callRetOps.flatMap fun op => cur.map fun r => op.1 r)
  listClosure step (FinEnum.card R) init

/-- Characterization of `extReachableR f`: `r ∈ extReachableR f ↔ ∃ w, f.toFunR w = r`. -/
theorem extReachableR_mem_iff {α R : Type} [FinEnum α] [Monoid R] [FinEnum R] [DecidableEq R]
    {V : VPAlphabet α} {E : ExtAlgebra R} (f : FreeExtHom V E) (r : R) :
    r ∈ extReachableR f ↔ ∃ w : WellMatchedWord V, f.toFunR w = r := by
  let allα := FinEnum.toList α
  let intElems : List R :=
    allα.filterMap fun c =>
      if hc : V.IsInt c then some (f.toFunR ⟨[c], .int hc⟩) else none
  let callRetOps : List E.O :=
    allα.flatMap fun a =>
      if ha : V.IsCall a then
        allα.filterMap fun b =>
          if hb : V.IsRet b then some (f.toFunO (Context.ofCallRet ha hb)) else none
      else []
  let init : List R := ((1 : R) :: intElems).dedup
  let step : List R → List R := fun cur =>
    (cur.flatMap fun r₁ => cur.map fun r₂ => r₁ * r₂) ++
    (callRetOps.flatMap fun op => cur.map fun r => op.1 r)
  have hdef : extReachableR f = listClosure step (FinEnum.card R) init := rfl
  rw [hdef]
  constructor
  · intro hr
    refine listClosure_invariant step (fun x => ∃ w : WellMatchedWord V, f.toFunR w = x)
      ?_ _ init ?_ r hr
    · intro L hL x hx
      simp only [step, List.mem_append, List.mem_flatMap, List.mem_map] at hx
      rcases hx with ⟨r₁, hr₁, r₂, hr₂, rfl⟩ | ⟨op, hop, r', hr', rfl⟩
      · obtain ⟨w₁, rfl⟩ := hL r₁ hr₁
        obtain ⟨w₂, rfl⟩ := hL r₂ hr₂
        exact ⟨w₁ * w₂, map_mul _ _ _⟩
      · obtain ⟨w', rfl⟩ := hL r' hr'
        simp only [callRetOps, List.mem_flatMap] at hop
        obtain ⟨a, _, hop'⟩ := hop
        split_ifs at hop' with ha
        · simp only [List.mem_filterMap] at hop'
          obtain ⟨b, _, hb_eq⟩ := hop'
          by_cases hb : V.IsRet b
          · simp only [hb, ↓reduceDIte, Option.some.injEq] at hb_eq
            subst hb_eq
            exact ⟨(Context.ofCallRet ha hb).apply w', (f.map_apply _ w').symm⟩
          · simp [hb] at hb_eq
        · simp at hop'
    · intro x hx
      simp only [init, List.mem_dedup, List.mem_cons, intElems, List.mem_filterMap] at hx
      rcases hx with rfl | ⟨c, _, hc_eq⟩
      · exact ⟨1, map_one _⟩
      · by_cases hc : V.IsInt c
        · simp only [hc, ↓reduceDIte, Option.some.injEq] at hc_eq
          exact ⟨⟨[c], .int hc⟩, hc_eq⟩
        · simp [hc] at hc_eq
  · rintro ⟨⟨val, prop⟩, rfl⟩
    have hclosed : ∀ x ∈ step (listClosure step (FinEnum.card R) init),
        x ∈ listClosure step (FinEnum.card R) init :=
      listClosure_closed step _ init (List.nodup_dedup _)
        (by rw [FinEnum.card_eq_fintypeCard]; omega)
    induction prop with
    | nil =>
      rw [show (⟨[], .nil⟩ : WellMatchedWord V) = 1 from rfl, map_one]
      exact listClosure_subset step _ init (List.mem_dedup.mpr List.mem_cons_self)
    | @int c hc =>
      apply listClosure_subset step _ init
      refine List.mem_dedup.mpr (List.mem_cons_of_mem _ ?_)
      simp only [intElems, List.mem_filterMap]
      exact ⟨c, FinEnum.mem_toList c, by simp [hc]⟩
    | @wrap a b u ha hb hu ih =>
      have hw : (⟨[a] ++ u ++ [b], .wrap ha hb hu⟩ : WellMatchedWord V) =
          (Context.ofCallRet ha hb).apply ⟨u, hu⟩ :=
        WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨u, hu⟩).symm
      rw [hw, ← f.map_apply]
      apply hclosed
      simp only [step, List.mem_append, List.mem_flatMap, List.mem_map]
      right
      refine ⟨f.toFunO (Context.ofCallRet ha hb), ?_, f.toFunR ⟨u, hu⟩, ih, rfl⟩
      simp only [callRetOps, List.mem_flatMap]
      refine ⟨a, FinEnum.mem_toList a, ?_⟩
      simp only [ha, ↓reduceDIte, List.mem_filterMap]
      exact ⟨b, FinEnum.mem_toList b, by simp [hb]⟩
    | @append u v hu hv ih1 ih2 =>
      have hw : (⟨u ++ v, .append hu hv⟩ : WellMatchedWord V) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
      rw [hw, map_mul]
      apply hclosed
      simp only [step, List.mem_append, List.mem_flatMap, List.mem_map]
      left
      exact ⟨_, ih1, _, ih2, rfl⟩

/-! ### Lemma `lemma Le`: finite Ext-algebra and DVPA for $L_e$ and $L_{e \uparrow}$ -/

/-- Carrier monoid $R' = R \cup O \cup \{\bot\}$ for Lemma `lemma Le` (`longversion.tex:7171`). -/
@[ext]
structure LeMonoid (R : Type) [Monoid R] (E : ExtAlgebra R) where
  /-- Underlying value: `some (inl r)` for $r \in R$, `some (inr e)` for $e \in O$, `none` for
  $\bot$. -/
  val : Option (R ⊕ E.O)

/-- Explicit `DecidableEq` instance on `LeMonoid R E`. -/
instance instDecidableEqLeMonoid (R : Type) [Monoid R] [DecidableEq R] (E : ExtAlgebra R)
    [DecidableEq E.O] : DecidableEq (LeMonoid R E) := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨LeMonoid.ext, congrArg LeMonoid.val⟩

/-- Explicit `FinEnum` instance on `LeMonoid R E`. -/
instance instFinEnumLeMonoid (R : Type) [Monoid R] [FinEnum R] (E : ExtAlgebra R)
    [FinEnum E.O] : FinEnum (LeMonoid R E) :=
  let : FinEnum (Option (R ⊕ E.O)) := finEnumOption
  FinEnum.ofEquiv (Option (R ⊕ E.O))
    { toFun := LeMonoid.val
      invFun := LeMonoid.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Monoid structure on `LeMonoid R E` (`longversion.tex:7174–7217`). -/
instance instMonoidLeMonoid (R : Type) [Monoid R] (E : ExtAlgebra R) : Monoid (LeMonoid R E) where
  one := ⟨some (Sum.inl 1)⟩
  mul x y :=
    match x.val, y.val with
    | some (Sum.inl r₁), some (Sum.inl r₂) => ⟨some (Sum.inl (r₁ * r₂))⟩
    | some (Sum.inl r), some (Sum.inr e) => ⟨some (Sum.inr (E.leftMulElem r * e))⟩
    | some (Sum.inr e), some (Sum.inl r) => ⟨some (Sum.inr (E.rightMulElem r * e))⟩
    | _, _ => ⟨none⟩
  one_mul x := by
    rcases x with ⟨_ | r | e⟩
    · rfl
    · apply LeMonoid.ext; change some (Sum.inl (1 * r)) = some (Sum.inl r); rw [one_mul]
    · apply LeMonoid.ext
      change some (Sum.inr (E.leftMulElem 1 * e)) = some (Sum.inr e)
      rw [E.leftMulElem_one, one_mul]
  mul_one x := by
    rcases x with ⟨_ | r | e⟩
    · rfl
    · apply LeMonoid.ext; change some (Sum.inl (r * 1)) = some (Sum.inl r); rw [mul_one]
    · apply LeMonoid.ext
      change some (Sum.inr (E.rightMulElem 1 * e)) = some (Sum.inr e)
      rw [E.rightMulElem_one, one_mul]
  mul_assoc x y z := by
    rcases x with ⟨_ | r₁ | e₁⟩ <;> rcases y with ⟨_ | r₂ | e₂⟩ <;> rcases z with ⟨_ | r₃ | e₃⟩
    all_goals
      try rfl
    · apply LeMonoid.ext
      change some (Sum.inl (r₁ * r₂ * r₃)) = some (Sum.inl (r₁ * (r₂ * r₃)))
      rw [mul_assoc]
    · apply LeMonoid.ext
      change some (Sum.inr (E.leftMulElem (r₁ * r₂) * e₃)) =
        some (Sum.inr (E.leftMulElem r₁ * (E.leftMulElem r₂ * e₃)))
      rw [E.leftMulElem_mul, mul_assoc]
    · apply LeMonoid.ext
      change some (Sum.inr (E.rightMulElem r₃ * (E.leftMulElem r₁ * e₂))) =
        some (Sum.inr (E.leftMulElem r₁ * (E.rightMulElem r₃ * e₂)))
      rw [← mul_assoc, ← mul_assoc, E.leftMulElem_comm_rightMulElem]
    · apply LeMonoid.ext
      change some (Sum.inr (E.rightMulElem r₃ * (E.rightMulElem r₂ * e₁))) =
        some (Sum.inr (E.rightMulElem (r₂ * r₃) * e₁))
      rw [E.rightMulElem_mul, mul_assoc]

/-- The full $\mathrm{Ext}$-algebra $(R', (R')^{R'})$ for Lemma `lemma Le`. -/
@[expose] def leExtAlgebra (R : Type) [Monoid R] (E : ExtAlgebra R) :
    ExtAlgebra (LeMonoid R E) :=
  ExtAlgebra.full (LeMonoid R E)

/-- The morphism $(\varphi', \psi')$ on `markedVPAlphabet V` constructed in Lemma `lemma Le`
(`longversion.tex:7220–7234`). -/
def leExtHom {α R : Type} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) : FreeExtHom (markedVPAlphabet V) (leExtAlgebra R E) :=
  freeExtHomOfGenerators
    (fun c =>
      match c.1, c.2 with
      | none, _ => ⟨some (Sum.inr 1)⟩
      | some a, ha => ⟨some (Sum.inl (f.toFunR ⟨[a], .int ha⟩))⟩)
    (fun a b =>
      match a.1, a.2, b.1, b.2 with
      | some a', ha, some b', hb =>
        let op := f.toFunO (Context.ofCallRet ha hb)
        ⟨fun x =>
          match x.val with
          | some (Sum.inl r) => ⟨some (Sum.inl (op.1 r))⟩
          | some (Sum.inr e) => ⟨some (Sum.inr (op * e))⟩
          | none => ⟨none⟩, trivial⟩
      | none, ha, _, _ => absurd ha (by simp [VPAlphabet.isCall_iff])
      | _, _, none, hb => absurd hb (by simp [VPAlphabet.isRet_iff]))

/-- Helper: words over `Option α` containing no `none` are `u.map some`. -/
private theorem exists_map_some_of_none_not_mem {α : Type*} (w : List (Option α))
    (h : none ∉ w) : ∃ u : List α, w = u.map some := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x w ih =>
    cases x with
    | none => exact absurd List.mem_cons_self h
    | some a =>
      obtain ⟨u, rfl⟩ := ih (fun hm => h (List.mem_cons_of_mem _ hm))
      exact ⟨a :: u, rfl⟩

/-- Helper: lifting `WellMatched (markedVPAlphabet V) (u.map some)` to `WellMatched V u`. -/
private theorem wellMatched_of_map_some {α : Type*} {V : VPAlphabet α} {u : List α}
    (h : WellMatched (markedVPAlphabet V) (u.map some)) : WellMatched V u := by
  have hgen : ∀ w : List (Option α), WellMatched (markedVPAlphabet V) w →
      ∀ u : List α, w = u.map some → WellMatched V u := by
    intro w hw
    induction hw with
    | nil =>
      intro u hu
      cases u with | nil => exact .nil | cons _ _ => simp at hu
    | @int c hc =>
      intro u hu
      cases u with
      | nil => simp at hu
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq] at hu
          obtain ⟨rfl, _⟩ := hu
          exact .int hc
        | cons _ _ => simp at hu
    | @wrap a b inner ha hb hinner ih =>
      intro u hu
      cases a with
      | none => simp [VPAlphabet.isCall_iff] at ha
      | some a' =>
        cases b with
        | none => simp [VPAlphabet.isRet_iff] at hb
        | some b' =>
          cases u with
          | nil => simp at hu
          | cons a'' rest =>
            simp only [List.cons_append, List.map_cons, List.cons.injEq] at hu
            obtain ⟨h1, h2⟩ := hu
            injection h1 with ha_eq; subst ha_eq
            have hne : rest ≠ [] := by
              intro hemp; rw [hemp] at h2; simp at h2
            have hsplit : rest = rest.dropLast ++ [rest.getLast hne] :=
              (List.dropLast_append_getLast hne).symm
            rw [hsplit, List.map_append, List.map_singleton, List.nil_append] at h2
            have hlen := congrArg List.length h2
            simp only [List.length_append, List.length_singleton] at hlen
            have ⟨hin_eq, hb_eq⟩ := List.append_inj h2 (by omega)
            have hb_val : b' = rest.getLast hne := by
              have := (List.cons.inj hb_eq).1
              injection this
            rw [hsplit, ← hb_val]
            simpa using WellMatched.wrap (V := V) ha hb (ih rest.dropLast hin_eq)
    | @append x y hx hy ih1 ih2 =>
      intro u hu
      have hx_len : x.length ≤ u.length := by
        have := congrArg List.length hu; simp at this; omega
      have hsplit : u = u.take x.length ++ u.drop x.length := (List.take_append_drop _ _).symm
      rw [hsplit, List.map_append] at hu
      have ⟨h1, h2⟩ := List.append_inj hu (by simp [hx_len])
      rw [hsplit]
      exact .append (ih1 _ h1) (ih2 _ h2)
  exact hgen (u.map some) h u rfl

/-- Helper: `WellMatched (markedVPAlphabet V) (u.map some ++ [none] ++ v.map some)` implies
`WellMatched V (u ++ v)`. -/
private theorem wellMatched_of_marked_split {α : Type*} {V : VPAlphabet α} {u v : List α}
    (h : WellMatched (markedVPAlphabet V) (u.map some ++ [none] ++ v.map some)) :
    WellMatched V (u ++ v) := by
  have h1 : heightDelta (markedVPAlphabet V) (u.map some ++ [none] ++ v.map some) = 0 :=
    h.heightDelta_eq_zero
  have hhd_map : ∀ w : List α, heightDelta (markedVPAlphabet V) (w.map some) = heightDelta V w := by
    intro w
    induction w with
    | nil =>
      exact (WellMatched.nil.heightDelta_eq_zero).trans (WellMatched.nil.heightDelta_eq_zero).symm
    | cons a w ih =>
      simp only [List.map_cons, heightDelta_cons, ih]
      rfl
  rw [wellMatched_iff_heightDelta]
  constructor
  · rw [heightDelta_append, ← hhd_map u, ← hhd_map v]
    rw [heightDelta_append, heightDelta_append, heightDelta_singleton] at h1
    have hnone : (markedVPAlphabet V).letterDelta none = 0 := rfl
    rw [hnone] at h1
    omega
  · intro p q hpq
    by_cases hle : p.length ≤ u.length
    · have hp_eq : p = u.take p.length := by
        have := congrArg (List.take p.length) hpq
        rw [List.take_left, List.take_append_of_le_length hle] at this
        exact this.symm
      have hpref : u = p ++ u.drop p.length := by
        conv_lhs => rw [← List.take_append_drop p.length u, ← hp_eq]
      have hsplit : u.map some ++ [none] ++ v.map some =
          p.map some ++ ((u.drop p.length).map some ++ [none] ++ v.map some) := by
        conv_lhs => rw [hpref]
        simp [List.map_append, List.append_assoc]
      have hnn := h.prefix_heightDelta_nonneg _ _ hsplit
      rwa [hhd_map] at hnn
    · have hu_lt : u.length < p.length := Nat.lt_of_not_ge hle
      have hp_split : p = u ++ p.drop u.length := by
        have htake : p.take u.length = u := by
          have := congrArg (List.take u.length) hpq
          rw [List.take_left, List.take_append_of_le_length (le_of_lt hu_lt)] at this
          exact this.symm
        conv_lhs => rw [← List.take_append_drop u.length p, htake]
      have hv_eq : v = p.drop u.length ++ q := by
        rw [hp_split, List.append_assoc] at hpq
        exact List.append_cancel_left hpq
      have hsplit : u.map some ++ [none] ++ v.map some =
          (u.map some ++ [none] ++ (p.drop u.length).map some) ++ q.map some := by
        conv_lhs => rw [hv_eq]
        simp [List.map_append, List.append_assoc]
      have hnn := h.prefix_heightDelta_nonneg _ _ hsplit
      rw [heightDelta_append, heightDelta_append, heightDelta_singleton, hhd_map, hhd_map] at hnn
      have hnone : (markedVPAlphabet V).letterDelta none = 0 := rfl
      rw [hnone] at hnn
      rw [hp_split, heightDelta_append]
      omega

/-- Exact 3-case evaluation formula for `leExtHom f` (`longversion.tex:7239–7303`). -/
theorem leExtHom_apply {α R : Type} [Monoid R] {V : VPAlphabet α} {E : ExtAlgebra R}
    (f : FreeExtHom V E) (w : WellMatchedWord (markedVPAlphabet V)) :
    (∀ u : List α, w.val = u.map some →
      ∃ hu : WellMatched V u, (leExtHom f).toFunR w = ⟨some (Sum.inl (f.toFunR ⟨u, hu⟩))⟩) ∧
    (∀ u v : List α, w.val = u.map some ++ [none] ++ v.map some →
      ∃ huv : WellMatched V (u ++ v),
        (leExtHom f).toFunR w = ⟨some (Sum.inr (f.toFunO ⟨u, v, huv⟩))⟩) ∧
    ((¬ ∃ u : List α, w.val = u.map some) →
     (¬ ∃ u v : List α, w.val = u.map some ++ [none] ++ v.map some) →
      (leExtHom f).toFunR w = ⟨none⟩) := by
  -- Helper: classify any list `l : List (Option α)` by the number of `none`s (0, 1, or ≥ 2)
  have hcount : ∀ l : List (Option α),
      (∃ u : List α, l = u.map some) ∨
      (∃ u v : List α, l = u.map some ++ [none] ++ v.map some) ∨
      ((¬ ∃ u : List α, l = u.map some) ∧
       (¬ ∃ u v : List α, l = u.map some ++ [none] ++ v.map some)) := by
    intro l
    by_cases h0 : ∃ u : List α, l = u.map some
    · exact Or.inl h0
    · by_cases h1 : ∃ u v : List α, l = u.map some ++ [none] ++ v.map some
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
  -- Helper: `u₁.map some ++ [none] ++ v₁.map some = u₂.map some ++ [none] ++ v₂.map some`
  -- implies `u₁ = u₂ ∧ v₁ = v₂`
  have hsplit_inj : ∀ {u₁ v₁ u₂ v₂ : List α},
      u₁.map some ++ [none] ++ v₁.map some = u₂.map some ++ [none] ++ v₂.map some →
      u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ h
    have hlen : u₁.length = u₂.length := by
      by_contra hne
      wlog hlt : u₁.length < u₂.length generalizing u₁ v₁ u₂ v₂
      · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
      have hget := congrArg (fun l => l[u₁.length]?) h
      have hl : (u₁.map some ++ [none] ++ v₁.map some)[u₁.length]? = some none := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]
        simp
      have hr : (u₂.map some ++ [none] ++ v₂.map some)[u₁.length]? = some (some u₂[u₁.length]) := by
        rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt]
        rfl
      rw [hl, hr] at hget
      cases hget
    have h' : u₁.map some ++ (none :: v₁.map some) = u₂.map some ++ (none :: v₂.map some) := by
      simpa [List.append_assoc] using h
    have ⟨h1, h2⟩ := List.append_inj h' (by simp [hlen])
    have hu := (List.map_injective_iff.mpr (Option.some_injective α)) h1
    have hv := (List.map_injective_iff.mpr (Option.some_injective α)) (List.cons.inj h2).2
    exact ⟨hu, hv⟩
  have hmain : ∀ {val : List (Option α)} (prop : WellMatched (markedVPAlphabet V) val),
      (∀ u : List α, val = u.map some →
        ∃ hu : WellMatched V u,
          (leExtHom f).toFunR ⟨val, prop⟩ = ⟨some (Sum.inl (f.toFunR ⟨u, hu⟩))⟩) ∧
      (∀ u v : List α, val = u.map some ++ [none] ++ v.map some →
        ∃ huv : WellMatched V (u ++ v),
          (leExtHom f).toFunR ⟨val, prop⟩ = ⟨some (Sum.inr (f.toFunO ⟨u, v, huv⟩))⟩) ∧
      ((¬ ∃ u : List α, val = u.map some) →
       (¬ ∃ u v : List α, val = u.map some ++ [none] ++ v.map some) →
        (leExtHom f).toFunR ⟨val, prop⟩ = ⟨none⟩) := by
    intro val prop
    induction prop with
    | nil =>
      refine ⟨fun u hu => ?_, fun u v huv => ?_, fun h1 _ => absurd ⟨[], rfl⟩ h1⟩
      · cases u with
        | nil =>
          refine ⟨.nil, ?_⟩
          rw [show (⟨[], .nil⟩ : WellMatchedWord _) = 1 from rfl, map_one,
            show (⟨[], .nil⟩ : WellMatchedWord V) = 1 from rfl, map_one]
          rfl
        | cons _ _ => simp at hu
      · exfalso; have := congrArg List.length huv; simp at this
    | @int c hc =>
      cases c with
      | none =>
        refine ⟨fun u hu => ?_, fun u v huv => ?_, fun _ h2 => absurd ⟨[], [], rfl⟩ h2⟩
        · exfalso
          cases u with
          | nil => simp at hu
          | cons a rest => simp at hu
        · obtain ⟨rfl, rfl⟩ := hsplit_inj (by simpa using huv :
              ([] : List α).map some ++ [none] ++ ([] : List α).map some = _)
          refine ⟨.nil, ?_⟩
          unfold leExtHom
          rw [freeExtHomOfGenerators_int _ _ none hc]
          rw [show (⟨[], [], .nil⟩ : Context V) = 1 from rfl, map_one]
      | some a =>
        refine ⟨fun u hu => ?_, fun u v huv => ?_, fun h1 _ => absurd ⟨[a], rfl⟩ h1⟩
        · cases u with
          | nil => simp at hu
          | cons a' rest =>
            cases rest with
            | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq] at hu
              injection hu.1 with ha_eq; subst ha_eq
              refine ⟨.int hc, ?_⟩
              unfold leExtHom
              rw [freeExtHomOfGenerators_int _ _ (some a) hc]
            | cons _ _ => simp at hu
        · exfalso
          have hmem : (none : Option α) ∈ [some a] := by rw [huv]; simp
          simp at hmem
    | @wrap a b inner ha hb hinner ih =>
      cases a with
      | none => exact absurd ha (by simp [VPAlphabet.isCall_iff])
      | some a' =>
        cases b with
        | none => exact absurd hb (by simp [VPAlphabet.isRet_iff])
        | some b' =>
          have haV : V.IsCall a' := ha
          have hbV : V.IsRet b' := hb
          have hstep : (leExtHom f).toFunR ⟨[some a'] ++ inner ++ [some b'], .wrap ha hb hinner⟩ =
              match ((leExtHom f).toFunR ⟨inner, hinner⟩).val with
              | some (Sum.inl r) =>
                ⟨some (Sum.inl ((f.toFunO (Context.ofCallRet haV hbV)).1 r))⟩
              | some (Sum.inr e) =>
                ⟨some (Sum.inr (f.toFunO (Context.ofCallRet haV hbV) * e))⟩
              | none => ⟨none⟩ := by
            have hw : (⟨[some a'] ++ inner ++ [some b'], .wrap ha hb hinner⟩ :
                WellMatchedWord (markedVPAlphabet V)) =
                (Context.ofCallRet ha hb).apply ⟨inner, hinner⟩ :=
              WellMatchedWord.ext (Context.ofCallRet_apply ha hb ⟨inner, hinner⟩).symm
            rw [hw, ← (leExtHom f).map_apply]
            unfold leExtHom
            rw [freeExtHomOfGenerators_callRet _ _ (some a') (some b') ha hb]
          refine ⟨fun u hu => ?_, fun u v huv => ?_, fun h1 h2 => ?_⟩
          · have hwm : WellMatched V u := wellMatched_of_map_some (hu ▸ .wrap ha hb hinner)
            have hno : none ∉ inner := fun hm => by
              have : none ∈ u.map some := by rw [← hu]; simp [hm]
              simp at this
            obtain ⟨u', hu'⟩ := exists_map_some_of_none_not_mem inner hno
            obtain ⟨hu'_wm, hin_eq⟩ := ih.1 u' hu'
            have hu_eq : u = [a'] ++ u' ++ [b'] := by
              apply (List.map_injective_iff.mpr (Option.some_injective α))
              rw [← hu, hu']; simp [List.map_append]
            refine ⟨hwm, ?_⟩
            rw [hstep, hin_eq]
            have hword : (⟨u, hwm⟩ : WellMatchedWord V) =
                (Context.ofCallRet haV hbV).apply ⟨u', hu'_wm⟩ :=
              WellMatchedWord.ext (by dsimp only; rw [Context.ofCallRet_apply, hu_eq])
            rw [hword, ← f.map_apply]
          · have huv_wm : WellMatched V (u ++ v) :=
              wellMatched_of_marked_split (huv ▸ .wrap ha hb hinner)
            cases u with
            | nil =>
              simp only [List.map_nil, List.nil_append, List.cons_append] at huv
              cases huv
            | cons a'' u' =>
              simp only [List.cons_append, List.map_cons, List.cons.injEq] at huv
              obtain ⟨ha_eq, hrest⟩ := huv
              injection ha_eq with ha''; subst ha''
              have hv_ne : v ≠ [] := by
                intro hemp
                rw [hemp] at hrest
                have hl := congrArg List.getLast? hrest
                rw [List.nil_append, List.getLast?_append_of_ne_nil _ (by simp),
                  List.getLast?_singleton, List.map_nil, List.append_nil,
                  List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at hl
                cases hl
              have hv_sp : v = v.dropLast ++ [v.getLast hv_ne] :=
                (List.dropLast_append_getLast hv_ne).symm
              rw [hv_sp, List.map_append, List.map_singleton, ← List.append_assoc,
                List.nil_append] at hrest
              have hlen := congrArg List.length hrest
              simp only [List.length_append, List.length_singleton] at hlen
              have ⟨hin_eq, hb_eq⟩ := List.append_inj hrest
                (by simp only [List.length_append, List.length_singleton]; omega)
              have hb_val : b' = v.getLast hv_ne := by
                have := (List.cons.inj hb_eq).1; injection this
              obtain ⟨huv'_wm, hval_in⟩ := ih.2.1 u' v.dropLast hin_eq
              refine ⟨huv_wm, ?_⟩
              rw [hstep, hval_in]
              have hctx : (⟨a' :: u', v, huv_wm⟩ : Context V) =
                  Context.ofCallRet haV hbV * ⟨u', v.dropLast, huv'_wm⟩ :=
                Context.ext (by simp)
                  (by simp [hb_val, ← hv_sp])
              rw [hctx, map_mul]
          · rcases hcount inner with ⟨u', hu'⟩ | ⟨u', v', huv'⟩ | ⟨hn1, hn2⟩
            · exfalso; exact h1 ⟨a' :: u' ++ [b'], by rw [hu']; simp [List.map_append]⟩
            · exfalso
              exact h2 ⟨a' :: u', v' ++ [b'], by
                rw [huv']; simp [List.map_append, List.append_assoc]⟩
            · rw [hstep, ih.2.2 hn1 hn2]
    | @append x y hx hy ih1 ih2 =>
      have hmul : (leExtHom f).toFunR ⟨x ++ y, .append hx hy⟩ =
          (leExtHom f).toFunR ⟨x, hx⟩ * (leExtHom f).toFunR ⟨y, hy⟩ := by
        have hw : (⟨x ++ y, .append hx hy⟩ : WellMatchedWord _) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [hw, map_mul]
      refine ⟨fun u hu => ?_, fun u v huv => ?_, fun h1 h2 => ?_⟩
      · have hwm : WellMatched V u := wellMatched_of_map_some (hu ▸ .append hx hy)
        have hx_len : x.length ≤ u.length := by
          have := congrArg List.length hu; simp at this; omega
        have hsp : u = u.take x.length ++ u.drop x.length := (List.take_append_drop _ _).symm
        rw [hsp, List.map_append] at hu
        have ⟨h1, h2⟩ := List.append_inj hu (by simp [hx_len])
        obtain ⟨hwx, hfx⟩ := ih1.1 _ h1
        obtain ⟨hwy, hfy⟩ := ih2.1 _ h2
        refine ⟨hwm, ?_⟩
        rw [hmul, hfx, hfy]
        have hword : (⟨u, hwm⟩ : WellMatchedWord V) =
            ⟨u.take x.length, hwx⟩ * ⟨u.drop x.length, hwy⟩ :=
          WellMatchedWord.ext hsp
        rw [hword, map_mul]
        rfl
      · have huv_wm : WellMatched V (u ++ v) :=
          wellMatched_of_marked_split (huv ▸ .append hx hy)
        by_cases hle : u.length < x.length
        · have hx_sp : x = u.map some ++ [none] ++ x.drop (u.length + 1) := by
            have h1 := congrArg (List.take (u.length + 1)) huv
            have hu1 : (u.map some ++ [none]).length = u.length + 1 := by simp
            rw [List.take_append_of_le_length (by omega : u.length + 1 ≤ x.length),
              List.take_append_of_le_length (by omega), ← hu1, List.take_length] at h1
            have h2 : x.take (u.length + 1) = u.map some ++ [none] := by
              simpa only [hu1] using h1
            conv_lhs => rw [← List.take_append_drop (u.length + 1) x, h2]
          have hno_y : none ∉ y := by
            intro hm
            have hget := congrArg (List.drop (u.length + 1)) huv
            have h1 : (u.map some ++ [none] ++ v.map some).drop (u.length + 1) = v.map some := by
              rw [List.drop_append]; simp
            have h2 : (x ++ y).drop (u.length + 1) = x.drop (u.length + 1) ++ y :=
              List.drop_append_of_le_length hle
            rw [h1, h2] at hget
            have : none ∈ v.map some := by rw [← hget]; exact List.mem_append_right _ hm
            simp at this
          have hno_x2 : none ∉ x.drop (u.length + 1) := by
            intro hm
            have hget := congrArg (List.drop (u.length + 1)) huv
            have h1 : (u.map some ++ [none] ++ v.map some).drop (u.length + 1) = v.map some := by
              rw [List.drop_append]; simp
            have h2 : (x ++ y).drop (u.length + 1) = x.drop (u.length + 1) ++ y :=
              List.drop_append_of_le_length hle
            rw [h1, h2] at hget
            have : none ∈ v.map some := by rw [← hget]; exact List.mem_append_left _ hm
            simp at this
          obtain ⟨v₁, hv₁⟩ := exists_map_some_of_none_not_mem _ hno_x2
          obtain ⟨v₂, hv₂⟩ := exists_map_some_of_none_not_mem y hno_y
          have hx_eq : x = u.map some ++ [none] ++ v₁.map some := by rw [← hv₁]; exact hx_sp
          obtain ⟨hwx, hfx⟩ := ih1.2.1 u v₁ hx_eq
          obtain ⟨hwy, hfy⟩ := ih2.1 v₂ hv₂
          have hv_eq : v = v₁ ++ v₂ := by
            have h_all : u.map some ++ [none] ++ (v₁ ++ v₂).map some =
                u.map some ++ [none] ++ v.map some := by
              rw [List.map_append, ← List.append_assoc, ← hx_eq, ← hv₂, huv]
            exact (hsplit_inj h_all).2.symm
          refine ⟨huv_wm, ?_⟩
          rw [hmul, hfx, hfy]
          have hctx : (⟨u, v, huv_wm⟩ : Context V) =
              Context.ofRight ⟨v₂, hwy⟩ * ⟨u, v₁, hwx⟩ := by
            ext <;> simp [hv_eq]
          rw [hctx, map_mul, f.map_rightMul]
          rfl
        · have hge : x.length ≤ u.length := Nat.le_of_not_lt hle
          have hno_x : none ∉ x := by
            intro hm
            have h1 := congrArg (List.take x.length) huv
            rw [List.take_left, List.append_assoc,
              List.take_append_of_le_length (by simpa using hge)] at h1
            have : none ∈ (u.map some).take x.length := by rw [← h1]; exact hm
            have : none ∈ u.map some := List.mem_of_mem_take this
            simp at this
          obtain ⟨u₁, hu₁⟩ := exists_map_some_of_none_not_mem x hno_x
          have hxlen : x.length = u₁.length := by rw [hu₁, List.length_map]
          have hu_sp : u = u₁ ++ u.drop u₁.length := by
            have h1 := congrArg (List.take u₁.length) huv
            rw [← hxlen, List.take_left, hxlen, List.append_assoc,
              List.take_append_of_le_length (by rw [List.length_map]; omega),
              ← List.map_take, hu₁] at h1
            have hu1_eq : u₁ = u.take u₁.length :=
              (List.map_injective_iff.mpr (Option.some_injective α)) h1
            conv_lhs => rw [← List.take_append_drop u₁.length u]
            rw [← hu1_eq]
          have hy_eq : y = (u.drop u₁.length).map some ++ [none] ++ v.map some := by
            have h1 : x ++ y = x ++ ((u.drop u₁.length).map some ++ [none] ++ v.map some) := by
              rw [huv, hu₁]
              conv_lhs => rw [hu_sp]
              simp only [List.map_append, List.append_assoc]
            exact List.append_cancel_left h1
          obtain ⟨hwx, hfx⟩ := ih1.1 u₁ hu₁
          obtain ⟨hwy, hfy⟩ := ih2.2.1 (u.drop u₁.length) v hy_eq
          refine ⟨huv_wm, ?_⟩
          rw [hmul, hfx, hfy]
          have hctx : (⟨u, v, huv_wm⟩ : Context V) =
              Context.ofLeft ⟨u₁, hwx⟩ * ⟨u.drop u₁.length, v, hwy⟩ :=
            Context.ext (by simp [← hu_sp]) (by simp)
          rw [hctx, map_mul, f.map_leftMul]
          rfl
      · rcases hcount x with ⟨u₁, hx1⟩ | ⟨u₁, v₁, hx2⟩ | ⟨hxn1, hxn2⟩ <;>
        rcases hcount y with ⟨u₂, hy1⟩ | ⟨u₂, v₂, hy2⟩ | ⟨hyn1, hyn2⟩
        · exfalso; exact h1 ⟨u₁ ++ u₂, by rw [hx1, hy1, List.map_append]⟩
        · exfalso
          exact h2 ⟨u₁ ++ u₂, v₂, by rw [hx1, hy2, List.map_append]; simp [List.append_assoc]⟩
        · rw [hmul, ih2.2.2 hyn1 hyn2]
          rcases (leExtHom f).toFunR ⟨x, hx⟩ with ⟨_ | _ | _⟩ <;> rfl
        · exfalso
          exact h2 ⟨u₁, v₁ ++ u₂, by rw [hx2, hy1, List.map_append, List.append_assoc]⟩
        · obtain ⟨_, hfx⟩ := ih1.2.1 u₁ v₁ hx2
          obtain ⟨_, hfy⟩ := ih2.2.1 u₂ v₂ hy2
          rw [hmul, hfx, hfy]; rfl
        · rw [hmul, ih2.2.2 hyn1 hyn2]
          rcases (leExtHom f).toFunR ⟨x, hx⟩ with ⟨_ | _ | _⟩ <;> rfl
        · rw [hmul, ih1.2.2 hxn1 hxn2]; rfl
        · rw [hmul, ih1.2.2 hxn1 hxn2]; rfl
        · rw [hmul, ih1.2.2 hxn1 hxn2]; rfl
  exact hmain w.prop

/-- Computable DVPA recognizing
$L_e = \{u \# v \mid uv \in \Sigma^\triangle, \psi(\mathrm{ext}_{u,v}) = e\}$ (Lemma `lemma Le`). -/
def dvpaLe {α R : Type} [Monoid R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) :
    DVPA (markedVPAlphabet V) (LeMonoid R E) (Option (LeMonoid R E × Option α)) :=
  extAlgebraToDVPA (leExtHom f) (fun x => decide (x = ⟨some (Sum.inr e)⟩))

/-- Exact language specification of `dvpaLe f e` (Lemma `lemma Le`). -/
theorem dvpaLe_language {α R : Type} [Monoid R] [DecidableEq R] {V : VPAlphabet α}
    {E : ExtAlgebra R} [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) (w : List (Option α)) :
    w ∈ (dvpaLe f e).language ↔
      ∃ c : Context V, w = c.left.map some ++ [none] ++ c.right.map some ∧ f.toFunO c = e := by
  rw [dvpaLe, extAlgebraToDVPA_language]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hwm, hval⟩
    by_cases h0 : ∃ u : List α, w = u.map some
    · obtain ⟨u, rfl⟩ := h0
      obtain ⟨_, heq⟩ := (leExtHom_apply f ⟨u.map some, hwm⟩).1 u rfl
      rw [heq] at hval; cases hval
    · by_cases h1 : ∃ u v : List α, w = u.map some ++ [none] ++ v.map some
      · obtain ⟨u, v, rfl⟩ := h1
        obtain ⟨huv, heq⟩ := (leExtHom_apply f ⟨_, hwm⟩).2.1 u v rfl
        rw [heq] at hval
        injection hval with h1; injection h1 with h2; injection h2 with h3
        exact ⟨⟨u, v, huv⟩, rfl, h3⟩
      · have heq := (leExtHom_apply f ⟨w, hwm⟩).2.2 h0 h1
        rw [heq] at hval; cases hval
  · rintro ⟨c, rfl, hfe⟩
    have hwm : WellMatched (markedVPAlphabet V)
        (c.left.map some ++ [none] ++ c.right.map some) := by
      have hmap : WellMatched (markedVPAlphabet V) ((c.left ++ c.right).map some) := by
        have hgen : ∀ x : List α, WellMatched V x →
            WellMatched (markedVPAlphabet V) (x.map some) := by
          intro x hx
          induction hx with
          | nil => exact .nil
          | int hc => exact .int (V := markedVPAlphabet V) (c := some _) hc
          | wrap ha hb _ ih =>
            have ha' : (markedVPAlphabet V).IsCall (some _) := ha
            have hb' : (markedVPAlphabet V).IsRet (some _) := hb
            simpa [List.map_append] using WellMatched.wrap (V := markedVPAlphabet V) ha' hb' ih
          | append _ _ ih1 ih2 => rw [List.map_append]; exact .append ih1 ih2
        exact hgen _ c.wellMatched
      rw [List.map_append] at hmap
      simpa [List.append_assoc] using hmap.insert_middle (.int (c := (none : Option α)) rfl)
    refine ⟨hwm, ?_⟩
    obtain ⟨huv, heq⟩ := (leExtHom_apply f ⟨_, hwm⟩).2.1 c.left c.right rfl
    rw [heq, show (⟨c.left, c.right, huv⟩ : Context V) = c from Context.ext rfl rfl, hfe]

/-- 3-state DVPA over `markedVPAlphabet V` accepting exactly the marked words $u \# v$ with
$uv \in \Sigma^\triangle$ and $\Delta(u) > 0$. -/
def dvpaDeltaPos {α : Type*} (V : VPAlphabet α) : DVPA (markedVPAlphabet V) (Option Bool) Bool where
  q0 := some false
  final s := s == some true
  bot := false
  delta s x γ :=
    match s, x with
    | some false, none => (if γ then some true else none, [γ])
    | some true, none => (none, [γ])
    | none, none => (none, [γ])
    | some flag, some a =>
      match V.kind a with
      | .call => (some flag, [true, γ])
      | .ret => (some flag, [])
      | .int => (some flag, [γ])
    | none, some a =>
      match V.kind a with
      | .call => (none, [true, γ])
      | .ret => (none, [])
      | .int => (none, [γ])
  call_spec := fun s x γ hx => by
    cases x with
    | none => simp [VPAlphabet.isCall_iff] at hx
    | some a =>
      have hka : V.kind a = .call := hx
      cases s with
      | none => exact ⟨none, true, by decide, by simp [hka]⟩
      | some flag => exact ⟨some flag, true, by decide, by simp [hka]⟩
  ret_spec := fun s x γ hx => by
    cases x with
    | none => simp [VPAlphabet.isRet_iff] at hx
    | some a =>
      have hka : V.kind a = .ret := hx
      cases s with
      | none => exact ⟨none, by simp [hka]⟩
      | some flag => exact ⟨some flag, by simp [hka]⟩
  int_spec := fun s x γ hx => by
    cases x with
    | none =>
      cases s with
      | none => exact ⟨none, rfl⟩
      | some flag => cases flag <;> exact ⟨_, rfl⟩
    | some a =>
      have hka : V.kind a = .int := hx
      cases s with
      | none => exact ⟨none, by simp [hka]⟩
      | some flag => exact ⟨some flag, by simp [hka]⟩

/-- Run invariant of `dvpaDeltaPos V` on `u.map some` from stack
`List.replicate k true ++ [false]`. -/
private theorem dvpaDeltaPos_run_some {α : Type*} (V : VPAlphabet α) (flag : Bool) (u : List α) :
    ∀ k : ℕ, (∀ p q, u = p ++ q → 0 ≤ (k : ℤ) + heightDelta V p) →
      (dvpaDeltaPos V).run (some flag) (u.map some) (List.replicate k true ++ [false]) =
        (some flag, List.replicate ((k : ℤ) + heightDelta V u).toNat true ++ [false]) := by
  induction u with
  | nil =>
    intro k _
    simp [DVPA.run_nil, WellMatched.nil.heightDelta_eq_zero]
  | cons a u ih =>
    intro k hnn
    have hcons : (a :: u).map some = some a :: u.map some := rfl
    rw [hcons]
    cases hka : V.kind a with
    | call =>
      have htop : ∃ γ β, List.replicate k true ++ [false] = γ :: β := by
        cases k with
        | zero => exact ⟨false, [], rfl⟩
        | succ k' => exact ⟨true, List.replicate k' true ++ [false], rfl⟩
      obtain ⟨γ, β, hst⟩ := htop
      rw [hst, DVPA.run_cons_cons]
      have hδ : (dvpaDeltaPos V).delta (some flag) (some a) γ = (some flag, [true, γ]) := by
        unfold dvpaDeltaPos; dsimp only; simp [hka]
      rw [hδ]
      have hst' : [true, γ] ++ β = List.replicate (k + 1) true ++ [false] := by
        have : γ :: β = List.replicate k true ++ [false] := hst.symm
        simp only [List.cons_append, List.nil_append, this, List.replicate_succ]
      rw [hst', ih (k + 1) (fun p q hpq => by
        have h := hnn (a :: p) q (by rw [hpq]; rfl)
        rw [heightDelta_cons, V.letterDelta_call hka] at h
        push_cast; omega)]
      rw [heightDelta_cons, V.letterDelta_call hka]
      congr 2; congr 1; push_cast; omega
    | int =>
      have htop : ∃ γ β, List.replicate k true ++ [false] = γ :: β := by
        cases k with
        | zero => exact ⟨false, [], rfl⟩
        | succ k' => exact ⟨true, List.replicate k' true ++ [false], rfl⟩
      obtain ⟨γ, β, hst⟩ := htop
      rw [hst, DVPA.run_cons_cons]
      have hδ : (dvpaDeltaPos V).delta (some flag) (some a) γ = (some flag, [γ]) := by
        unfold dvpaDeltaPos; dsimp only; simp [hka]
      rw [hδ]
      have hst' : [γ] ++ β = List.replicate k true ++ [false] := by
        simpa using hst.symm
      rw [hst', ih k (fun p q hpq => by
        have h := hnn (a :: p) q (by rw [hpq]; rfl)
        rw [heightDelta_cons, V.letterDelta_int hka] at h
        omega)]
      rw [heightDelta_cons, V.letterDelta_int hka]
      congr 2; congr 1; omega
    | ret =>
      have hk_pos : 1 ≤ k := by
        have h := hnn [a] u rfl
        rw [heightDelta_singleton, V.letterDelta_ret hka] at h
        omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [List.replicate_succ, List.cons_append, DVPA.run_cons_cons]
      have hδ : (dvpaDeltaPos V).delta (some flag) (some a) true = (some flag, []) := by
        unfold dvpaDeltaPos; dsimp only; simp [hka]
      rw [hδ, List.nil_append, ih k' (fun p q hpq => by
        have h := hnn (a :: p) q (by rw [hpq]; rfl)
        rw [heightDelta_cons, V.letterDelta_ret hka] at h
        push_cast at h; omega)]
      rw [heightDelta_cons, V.letterDelta_ret hka]
      congr 2; congr 1; push_cast; omega

private theorem dvpaDeltaPos_run_none {α : Type*} (V : VPAlphabet α) (w : List (Option α))
    (β : List Bool) : ((dvpaDeltaPos V).run none w β).1 = none := by
  induction w generalizing β with
  | nil => simp [DVPA.run_nil]
  | cons x w ih =>
    cases β with
    | nil => simp [DVPA.run_empty_stack]
    | cons γ β =>
      rw [DVPA.run_cons_cons]
      have h1 : ((dvpaDeltaPos V).delta none x γ).1 = none := by
        cases x with
        | none => rfl
        | some a => unfold dvpaDeltaPos; dsimp only; cases V.kind a <;> rfl
      rw [h1]; exact ih _

/-- Language of `dvpaDeltaPos V` on split words `u.map some ++ [none] ++ v.map some` with
`c : Context V`: accepts iff `0 < c.delta`. -/
theorem dvpaDeltaPos_mem_iff {α : Type*} {V : VPAlphabet α} (c : Context V) :
    c.left.map some ++ [none] ++ c.right.map some ∈ (dvpaDeltaPos V).language ↔ 0 < c.delta := by
  have hq0 : (dvpaDeltaPos V).q0 = some false := rfl
  have hbot : (dvpaDeltaPos V).bot = false := rfl
  rw [DVPA.mem_language, hq0, hbot, DVPA.run_append, DVPA.run_append]
  have hpref_u : ∀ p q, c.left = p ++ q → 0 ≤ (0 : ℤ) + heightDelta V p := by
    intro p q hpq
    rw [zero_add]
    exact c.wellMatched.prefix_heightDelta_nonneg p (q ++ c.right) (by rw [hpq, List.append_assoc])
  have hrun_u := dvpaDeltaPos_run_some V false c.left 0 hpref_u
  simp only [List.replicate_zero, List.nil_append, Int.ofNat_zero, zero_add] at hrun_u
  rw [hrun_u]
  dsimp only
  have hu_nn : 0 ≤ c.delta := by
    rw [Context.delta_eq]
    exact c.wellMatched.prefix_heightDelta_nonneg c.left c.right rfl
  have hpref_v : ∀ p q, c.right = p ++ q →
      0 ≤ ((heightDelta V c.left).toNat : ℤ) + heightDelta V p := by
    intro p q hpq
    have hnn := c.wellMatched.prefix_heightDelta_nonneg (c.left ++ p) q
      (by rw [hpq, List.append_assoc])
    rw [heightDelta_append] at hnn
    have hto : ((heightDelta V c.left).toNat : ℤ) = heightDelta V c.left :=
      Int.toNat_of_nonneg (by rwa [← Context.delta_eq])
    rw [hto]; exact hnn
  cases hd : (heightDelta V c.left).toNat with
  | zero =>
    have hnotpos : ¬ 0 < c.delta := by rw [Context.delta_eq]; omega
    simp only [hnotpos, iff_false]
    rintro ⟨hfin, _⟩
    simp only [List.replicate_zero, List.nil_append, DVPA.run_cons_cons, DVPA.run_nil] at hfin
    have hδ : (dvpaDeltaPos V).delta (some false) none false = (none, [false]) := rfl
    rw [hδ, dvpaDeltaPos_run_none] at hfin
    cases hfin
  | succ k =>
    have hpos : 0 < c.delta := by rw [Context.delta_eq]; omega
    simp only [hpos, iff_true]
    rw [List.replicate_succ, List.cons_append, DVPA.run_cons_cons, DVPA.run_nil]
    have hδ : (dvpaDeltaPos V).delta (some false) none true = (some true, [true]) := rfl
    rw [hδ]
    have hst : [true] ++ (List.replicate k true ++ [false]) =
        List.replicate (k + 1) true ++ [false] := rfl
    rw [hst, dvpaDeltaPos_run_some V true c.right (k + 1) (by rw [← hd]; exact hpref_v)]
    have htot : ((k + 1 : ℕ) : ℤ) + heightDelta V c.right = 0 := by
      have h0 := c.wellMatched.heightDelta_eq_zero
      rw [heightDelta_append] at h0
      have hto : ((heightDelta V c.left).toNat : ℤ) = heightDelta V c.left :=
        Int.toNat_of_nonneg (by rwa [← Context.delta_eq])
      rw [← hd, hto]; exact h0
    rw [htot]
    exact ⟨rfl, rfl⟩

/-- Computable DVPA recognizing $L_{e \uparrow} = \{u \# v \in L_e \mid \Delta(u) > 0\}$. -/
def dvpaLeUp {α R : Type} [Monoid R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) :=
  dvpaInter (dvpaLe f e) (dvpaDeltaPos V)

/-- Exact language specification of `dvpaLeUp f e`. -/
theorem dvpaLeUp_language {α R : Type} [Monoid R] [DecidableEq R] {V : VPAlphabet α}
    {E : ExtAlgebra R} [DecidableEq E.O] (f : FreeExtHom V E) (e : E.O) (w : List (Option α)) :
    w ∈ (dvpaLeUp f e).language ↔
      ∃ c : Context V, w = c.left.map some ++ [none] ++ c.right.map some ∧
        0 < c.delta ∧ f.toFunO c = e := by
  rw [dvpaLeUp, dvpaInter_language, dvpaLe_language]
  constructor
  · rintro ⟨⟨c, rfl, hfe⟩, hpos⟩
    exact ⟨c, rfl, (dvpaDeltaPos_mem_iff c).mp hpos, hfe⟩
  · rintro ⟨c, rfl, hpos, hfe⟩
    exact ⟨⟨c, rfl, hfe⟩, (dvpaDeltaPos_mem_iff c).mpr hpos⟩

/-! ### Proposition `prop quasi`: decidability of quasi-aperiodicity -/

/-- Computable check that a `Finset M` forms a non-trivial group under multiplication of `M`. -/
def isNontrivialGroupFinset {M : Type*} [Semigroup M] [DecidableEq M] (U : Finset M) : Bool :=
  decide (2 ≤ U.card) &&
    decide (∀ x ∈ U, ∀ y ∈ U, x * y ∈ U) &&
    decide (∃ e ∈ U, (∀ x ∈ U, e * x = x ∧ x * e = x) ∧
      (∀ x ∈ U, ∃ y ∈ U, x * y = e ∧ y * x = e))

theorem isNontrivialGroupFinset_iff {M : Type*} [Semigroup M] [DecidableEq M] (U : Finset M) :
    isNontrivialGroupFinset U = true ↔
      IsGroupSubset (U : Set M) ∧ ¬ (U : Set M).Subsingleton := by
  simp only [isNontrivialGroupFinset, Bool.and_eq_true, decide_eq_true_eq,
    isGroupSubset_iff, Finset.mem_coe]
  constructor
  · rintro ⟨⟨hcard, hmul⟩, ⟨e, he, hid, hinv⟩⟩
    refine ⟨⟨e, he, hmul, hid, hinv⟩, fun hsub => ?_⟩
    have hle : U.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => hsub ha hb
    omega
  · rintro ⟨⟨e, he, hmul, hid, hinv⟩, hnot⟩
    have hcard : 2 ≤ U.card := by
      by_contra hlt
      apply hnot
      intro a ha b hb
      exact (Finset.card_le_one (s := U)).mp (by omega) a ha b hb
    exact ⟨⟨hcard, hmul⟩, ⟨e, he, hid, hinv⟩⟩

/-- Proposition `prop quasi` (Point 2(a) of Proposition `prop effectivity`): computable decision
procedure for quasi-aperiodicity of a finite $\mathrm{Ext}$-algebra morphism `f`. Returns `none`
iff `f` is quasi-aperiodic, or `some (k, l)` witnessing non-aperiodicity of
$\psi(\mathrm{ExtMon}(\Sigma^\triangle)^{k,l})$. -/
def decideQuasiAperiodic {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) : Option (ℕ × ℕ) :=
  let feΓ : FinEnum (Option (LeMonoid R E × Option α)) :=
    @finEnumOption (LeMonoid R E × Option α)
      (@FinEnum.prod (LeMonoid R E) (Option α) _ finEnumOption)
  let repOf : E.O → SemilinearRep 2 := fun e =>
    @dvpaMarkedParikhRep α (LeMonoid R E) (Option (LeMonoid R E × Option α))
      _ _ feΓ _ _ V (dvpaLe f e)
  (FinEnum.toList (Finset E.O)).findSome? fun U =>
    if isNontrivialGroupFinset U then
      match (FinEnum.toList E.O).filter (fun e => decide (e ∈ U)) with
      | [] => none
      | e₀ :: rest =>
        (decideSemilinearInterWitness (repOf e₀) (rest.map repOf)).map fun p => (p 0, p 1)
    else none

/-- Soundness and completeness of `decideQuasiAperiodic` (Proposition `prop quasi`). -/
theorem decideQuasiAperiodic_spec {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) :
    (decideQuasiAperiodic f = none ↔ IsQuasiAperiodicExtHom f) ∧
    (∀ k l, decideQuasiAperiodic f = some (k, l) →
      ¬ IsAperiodicSubset (f.toFunO '' contextOfLengths V k l)) := by
  let feΓ : FinEnum (Option (LeMonoid R E × Option α)) :=
    @finEnumOption (LeMonoid R E × Option α)
      (@FinEnum.prod (LeMonoid R E) (Option α) _ finEnumOption)
  let repOf : E.O → SemilinearRep 2 := fun e =>
    @dvpaMarkedParikhRep α (LeMonoid R E) (Option (LeMonoid R E × Option α))
      _ _ feΓ _ _ V (dvpaLe f e)
  have hrep_spec : ∀ (e : E.O) (p : Fin 2 → ℕ),
      p ∈ (repOf e).toSet ↔ e ∈ f.toFunO '' contextOfLengths V (p 0) (p 1) := by
    intro e p
    have hsp := @dvpaMarkedParikhRep_spec α (LeMonoid R E) (Option (LeMonoid R E × Option α))
      _ _ _ feΓ _ V (dvpaLe f e)
    dsimp only [repOf]
    rw [hsp]
    simp only [Set.mem_ofPred_eq, dvpaLe_language]
    constructor
    · rintro ⟨u, v, ⟨c, hceq, hfe⟩, hp0, hp1⟩
      have hlen_u : u.length = c.left.length := by
        by_contra hne
        wlog hlt : u.length < c.left.length generalizing u v c
        · have hgt : c.left.length < u.length := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
          have hget := congrArg (fun l => l[c.left.length]?) hceq
          have hl : (u.map some ++ [none] ++ v.map some)[c.left.length]? =
              some (some u[c.left.length]) := by
            rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
              List.getElem?_eq_getElem hgt]; rfl
          have hr : (c.left.map some ++ [none] ++ c.right.map some)[c.left.length]? =
              some none := by
            rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
          rw [hl, hr] at hget; cases hget
        have hget := congrArg (fun l => l[u.length]?) hceq
        have hl : (u.map some ++ [none] ++ v.map some)[u.length]? = some none := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
        have hr : (c.left.map some ++ [none] ++ c.right.map some)[u.length]? =
            some (some c.left[u.length]) := by
          rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
            List.getElem?_eq_getElem hlt]; rfl
        rw [hl, hr] at hget; cases hget
      have hlen_v : v.length = c.right.length := by
        have := congrArg List.length hceq
        simp only [List.length_append, List.length_map, List.length_singleton] at this
        omega
      exact ⟨c, ⟨by rw [hp0, hlen_u], by rw [hp1, hlen_v]⟩, hfe⟩
    · rintro ⟨c, ⟨hcl, hcr⟩, hfe⟩
      exact ⟨c.left, c.right, ⟨c, rfl, hfe⟩, hcl.symm, hcr.symm⟩
  have hsound : ∀ k l, decideQuasiAperiodic f = some (k, l) →
      ¬ IsAperiodicSubset (f.toFunO '' contextOfLengths V k l) := by
    intro k l hsome haper
    unfold decideQuasiAperiodic at hsome
    obtain ⟨U, _, hUres⟩ := List.exists_of_findSome?_eq_some hsome
    by_cases hgrp : isNontrivialGroupFinset U = true
    · simp only [hgrp, ↓reduceIte] at hUres
      obtain ⟨hG, hnt⟩ := (isNontrivialGroupFinset_iff U).mp hgrp
      cases hfilt : (FinEnum.toList E.O).filter (fun e => decide (e ∈ U)) with
      | nil => rw [hfilt] at hUres; cases hUres
      | cons e₀ rest =>
        rw [hfilt] at hUres
        change Option.map (fun p => (p 0, p 1))
          (decideSemilinearInterWitness (repOf e₀) (rest.map repOf)) = some (k, l) at hUres
        cases hinter : decideSemilinearInterWitness (repOf e₀) (rest.map repOf) with
        | none => rw [hinter] at hUres; cases hUres
        | some p =>
          rw [hinter] at hUres
          injection hUres with hpair
          injection hpair with hp0 hp1
          subst hp0; subst hp1
          obtain ⟨hp_e0, hp_rest⟩ := (decideSemilinearInterWitness_spec _ _).1 p hinter
          have hsub : (U : Set E.O) ⊆ f.toFunO '' contextOfLengths V (p 0) (p 1) := by
            intro e he
            have he_filt : e ∈ e₀ :: rest := by
              rw [← hfilt, List.mem_filter]
              exact ⟨FinEnum.mem_toList e, decide_eq_true he⟩
            rcases List.mem_cons.mp he_filt with rfl | hrest
            · exact (hrep_spec e p).mp hp_e0
            · exact (hrep_spec e p).mp (hp_rest (repOf e) (List.mem_map_of_mem hrest))
          exact hnt (haper (U : Set E.O) hsub hG)
    · rw [Bool.eq_false_iff.mpr hgrp] at hUres
      simp at hUres
  refine ⟨⟨?_, ?_⟩, hsound⟩
  · intro hnone k l G hGsub hGgrp
    by_contra hnt
    classical
    let U : Finset E.O := Set.toFinset G
    have hUcoe : (U : Set E.O) = G := Set.coe_toFinset G
    have hgrp : isNontrivialGroupFinset U = true :=
      (isNontrivialGroupFinset_iff U).mpr (by rw [hUcoe]; exact ⟨hGgrp, hnt⟩)
    have hU_none := List.findSome?_eq_none_iff.mp hnone U (FinEnum.mem_toList U)
    dsimp only at hU_none
    rw [hgrp] at hU_none
    cases hfilt : (FinEnum.toList E.O).filter (fun e => decide (e ∈ U)) with
    | nil =>
      obtain ⟨e, he, _⟩ := hGgrp
      have heU : e ∈ U := by rw [← Finset.mem_coe, hUcoe]; exact he
      have : e ∈ (FinEnum.toList E.O).filter (fun x => decide (x ∈ U)) :=
        List.mem_filter.mpr ⟨FinEnum.mem_toList e, decide_eq_true heU⟩
      rw [hfilt] at this; simp at this
    | cons e₀ rest =>
      rw [hfilt] at hU_none
      let p : Fin 2 → ℕ := ![k, l]
      have hp_mem : ∀ e ∈ e₀ :: rest, p ∈ (repOf e).toSet := by
        intro e he
        rw [← hfilt, List.mem_filter, decide_eq_true_eq] at he
        have heG : e ∈ G := by rw [← hUcoe]; exact he.2
        exact (hrep_spec e p).mpr (hGsub heG)
      obtain ⟨q, hq⟩ := (decideSemilinearInterWitness_spec (repOf e₀) (rest.map repOf)).2
        ⟨p, hp_mem e₀ List.mem_cons_self, fun S hS => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hS
          exact hp_mem e (List.mem_cons_of_mem _ he)⟩
      change Option.map (fun p => (p 0, p 1))
        (decideSemilinearInterWitness (repOf e₀) (rest.map repOf)) = none at hU_none
      rw [hq] at hU_none
      simp at hU_none
  · intro hqa
    cases hres : decideQuasiAperiodic f with
    | none => rfl
    | some kl => exact absurd (hqa kl.1 kl.2) (hsound kl.1 kl.2 hres)

/-! ### Proposition `prop length effectivity`: decidability of length-synchronicity -/

/-- Computable test for $F$-reachability of `e : E.O` in a finite $\mathrm{Ext}$-algebra. -/
def isReachableOBool {R : Type} [Monoid R] [FinEnum R] (E : ExtAlgebra R) [FinEnum E.O]
    (Fb : R → Bool) (e : E.O) : Bool :=
  (FinEnum.toList R).any fun r => (FinEnum.toList E.O).any fun g => Fb (g.1 (e.1 r))

theorem isReachableOBool_iff {R : Type} [Monoid R] [FinEnum R] (E : ExtAlgebra R) [FinEnum E.O]
    (Fb : R → Bool) (e : E.O) :
    isReachableOBool E Fb e = true ↔ IsReachableO E { r | Fb r = true } e := by
  simp only [isReachableOBool, List.any_eq_true, isReachableO_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, _, g, _, h⟩; exact ⟨r, g, h⟩
  · rintro ⟨r, g, h⟩; exact ⟨r, FinEnum.mem_toList r, g, FinEnum.mem_toList g, h⟩

/-- Proposition `prop length effectivity` (Point 2(b) of Proposition `prop effectivity`):
computable decision procedure for $F$-length-synchronicity of a finite $\mathrm{Ext}$-algebra
morphism `f`. Returns `none` iff `f` is $F$-length-synchronous, or `some (k, l, k', l')` with
$k, l, k', l' > 0$ and $k / l \neq k' / l'$ witnessed by some $F$-reachable idempotent $e \in O$. -/
def decideLengthSynchronous {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (Fb : R → Bool) :
    Option (ℕ × ℕ × ℕ × ℕ) :=
  let feQ : FinEnum (LeMonoid R E × Option Bool) :=
    @FinEnum.prod (LeMonoid R E) (Option Bool) _ (@finEnumOption Bool finEnumBool)
  let feΓ : FinEnum (Option (LeMonoid R E × Option α) × Bool) :=
    @FinEnum.prod (Option (LeMonoid R E × Option α)) Bool
      (@finEnumOption (LeMonoid R E × Option α)
        (@FinEnum.prod (LeMonoid R E) (Option α) _ finEnumOption))
      finEnumBool
  (FinEnum.toList E.O).findSome? fun e =>
    if isReachableOBool E Fb e && decide (e * e = e) then
      let S := @dvpaMarkedParikhRep α (LeMonoid R E × Option Bool)
        (Option (LeMonoid R E × Option α) × Bool) _ feQ feΓ _ _ V (dvpaLeUp f e)
      (decideCollinear2 S).map fun p => (p.1 0, p.1 1, p.2 0, p.2 1)
    else none

/-- Soundness and completeness of `decideLengthSynchronous` (Proposition
`prop length effectivity`). -/
theorem decideLengthSynchronous_spec {α R : Type} [FinEnum α] [DecidableEq α]
    [Monoid R] [FinEnum R] [DecidableEq R] {V : VPAlphabet α} {E : ExtAlgebra R}
    [FinEnum E.O] [DecidableEq E.O] (f : FreeExtHom V E) (Fb : R → Bool) :
    (decideLengthSynchronous f Fb = none ↔ IsLengthSynchronousHom f { r | Fb r = true }) ∧
    (∀ k l k' l', decideLengthSynchronous f Fb = some (k, l, k', l') →
      0 < k ∧ 0 < l ∧ 0 < k' ∧ 0 < l' ∧ k * l' ≠ k' * l ∧
      ∃ e : E.O, IsReachableO E { r | Fb r = true } e ∧ e * e = e ∧
        ∃ c₁ c₂ : Context V, f.toFunO c₁ = e ∧ f.toFunO c₂ = e ∧
          0 < c₁.delta ∧ 0 < c₂.delta ∧
          c₁.left.length = k ∧ c₁.right.length = l ∧
          c₂.left.length = k' ∧ c₂.right.length = l') := by
  let feQ : FinEnum (LeMonoid R E × Option Bool) :=
    @FinEnum.prod (LeMonoid R E) (Option Bool) _ (@finEnumOption Bool finEnumBool)
  let feΓ : FinEnum (Option (LeMonoid R E × Option α) × Bool) :=
    @FinEnum.prod (Option (LeMonoid R E × Option α)) Bool
      (@finEnumOption (LeMonoid R E × Option α)
        (@FinEnum.prod (LeMonoid R E) (Option α) _ finEnumOption))
      finEnumBool
  let repUp : E.O → SemilinearRep 2 := fun e =>
    @dvpaMarkedParikhRep α (LeMonoid R E × Option Bool)
      (Option (LeMonoid R E × Option α) × Bool) _ feQ feΓ _ _ V (dvpaLeUp f e)
  have hrep_spec : ∀ (e : E.O) (p : Fin 2 → ℕ),
      p ∈ (repUp e).toSet ↔
        ∃ c : Context V, f.toFunO c = e ∧ 0 < c.delta ∧
          c.left.length = p 0 ∧ c.right.length = p 1 := by
    intro e p
    have hsp := @dvpaMarkedParikhRep_spec α (LeMonoid R E × Option Bool)
      (Option (LeMonoid R E × Option α) × Bool) _ feQ _ feΓ _ V (dvpaLeUp f e)
    dsimp only [repUp]
    rw [hsp]
    simp only [Set.mem_ofPred_eq, dvpaLeUp_language]
    constructor
    · rintro ⟨u, v, ⟨c, hceq, hpos, hfe⟩, hp0, hp1⟩
      have hlen_u : u.length = c.left.length := by
        by_contra hne
        wlog hlt : u.length < c.left.length generalizing u v c
        · have hgt : c.left.length < u.length := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
          have hget := congrArg (fun l => l[c.left.length]?) hceq
          have hl : (u.map some ++ [none] ++ v.map some)[c.left.length]? =
              some (some u[c.left.length]) := by
            rw [List.append_assoc, List.getElem?_append_left (by simp [hgt]), List.getElem?_map,
              List.getElem?_eq_getElem hgt]; rfl
          have hr : (c.left.map some ++ [none] ++ c.right.map some)[c.left.length]? =
              some none := by
            rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
          rw [hl, hr] at hget; cases hget
        have hget := congrArg (fun l => l[u.length]?) hceq
        have hl : (u.map some ++ [none] ++ v.map some)[u.length]? = some none := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
        have hr : (c.left.map some ++ [none] ++ c.right.map some)[u.length]? =
            some (some c.left[u.length]) := by
          rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
            List.getElem?_eq_getElem hlt]; rfl
        rw [hl, hr] at hget; cases hget
      have hlen_v : v.length = c.right.length := by
        have := congrArg List.length hceq
        simp only [List.length_append, List.length_map, List.length_singleton] at this
        omega
      exact ⟨c, hfe, hpos, by omega, by omega⟩
    · rintro ⟨c, hfe, hpos, hcl, hcr⟩
      exact ⟨c.left, c.right, ⟨c, rfl, hpos, hfe⟩, hcl.symm, hcr.symm⟩
  have hrep_pos : ∀ e : E.O, ∀ v ∈ (repUp e).toSet, 0 < v 0 ∧ 0 < v 1 := by
    intro e v hv
    obtain ⟨c, _, hpos, hcl, hcr⟩ := (hrep_spec e v).mp hv
    have ⟨h1, h2⟩ := c.lengths_pos_of_delta_pos hpos
    exact ⟨hcl ▸ h1, hcr ▸ h2⟩
  have hsound : ∀ k l k' l', decideLengthSynchronous f Fb = some (k, l, k', l') →
      0 < k ∧ 0 < l ∧ 0 < k' ∧ 0 < l' ∧ k * l' ≠ k' * l ∧
      ∃ e : E.O, IsReachableO E { r | Fb r = true } e ∧ e * e = e ∧
        ∃ c₁ c₂ : Context V, f.toFunO c₁ = e ∧ f.toFunO c₂ = e ∧
          0 < c₁.delta ∧ 0 < c₂.delta ∧
          c₁.left.length = k ∧ c₁.right.length = l ∧
          c₂.left.length = k' ∧ c₂.right.length = l' := by
    intro k l k' l' hsome
    unfold decideLengthSynchronous at hsome
    obtain ⟨e, _, he_res⟩ := List.exists_of_findSome?_eq_some hsome
    by_cases hcond : (isReachableOBool E Fb e && decide (e * e = e)) = true
    · simp only [hcond, ↓reduceIte] at he_res
      simp only [Bool.and_eq_true, decide_eq_true_eq, isReachableOBool_iff] at hcond
      cases hcol : decideCollinear2 (repUp e) with
      | none => rw [hcol] at he_res; cases he_res
      | some p =>
        rw [hcol] at he_res
        obtain ⟨hv1, hv2, hnotcol⟩ := (decideCollinear2_spec (repUp e) (hrep_pos e)).1 p.1 p.2 hcol
        have hpos1 := hrep_pos e p.1 hv1
        have hpos2 := hrep_pos e p.2 hv2
        obtain ⟨c₁, hfe₁, hd₁, hcl₁, hcr₁⟩ := (hrep_spec e p.1).mp hv1
        obtain ⟨c₂, hfe₂, hd₂, hcl₂, hcr₂⟩ := (hrep_spec e p.2).mp hv2
        injection he_res with h4
        injection h4 with hk hrest
        injection hrest with hl hrest2
        injection hrest2 with hk' hl'
        subst hk; subst hl; subst hk'; subst hl'
        exact ⟨hpos1.1, hpos1.2, hpos2.1, hpos2.2, hnotcol, e, hcond.1, hcond.2,
          c₁, c₂, hfe₁, hfe₂, hd₁, hd₂, hcl₁, hcr₁, hcl₂, hcr₂⟩
    · rw [Bool.eq_false_iff.mpr hcond] at he_res
      simp at he_res
  refine ⟨⟨?_, ?_⟩, hsound⟩
  · intro hnone e hreach hidem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    have he_none := List.findSome?_eq_none_iff.mp hnone e (FinEnum.mem_toList e)
    dsimp only at he_none
    have hcond : (isReachableOBool E Fb e && decide (e * e = e)) = true := by
      simp [isReachableOBool_iff, hreach, hidem]
    rw [hcond] at he_none
    have hcol_none : decideCollinear2 (repUp e) = none := by
      cases hcol : decideCollinear2 (repUp e) with
      | none => rfl
      | some p => rw [hcol] at he_none; simp at he_none
    have hall := (decideCollinear2_spec (repUp e) (hrep_pos e)).2 hcol_none
    have hv1 : ![c₁.left.length, c₁.right.length] ∈ (repUp e).toSet :=
      (hrep_spec e _).mpr ⟨c₁, hc₁, hd₁, rfl, rfl⟩
    have hv2 : ![c₂.left.length, c₂.right.length] ∈ (repUp e).toSet :=
      (hrep_spec e _).mpr ⟨c₂, hc₂, hd₂, rfl, rfl⟩
    exact hall _ hv1 _ hv2
  · intro hls
    cases hres : decideLengthSynchronous f Fb with
    | none => rfl
    | some quad =>
      rcases quad with ⟨k, l, k', l'⟩
      obtain ⟨_, _, _, _, hne, e, hreach, hidem, c₁, c₂, hfe₁, hfe₂, hd₁, hd₂, hcl₁, hcr₁, hcl₂,
        hcr₂⟩ := hsound k l k' l' hres
      have heq := hls e hreach hidem c₁ hfe₁ c₂ hfe₂ hd₁ hd₂
      rw [hcl₁, hcr₁, hcl₂, hcr₂] at heq
      exact absurd heq hne

end Papers.arxiv_2302_13116
