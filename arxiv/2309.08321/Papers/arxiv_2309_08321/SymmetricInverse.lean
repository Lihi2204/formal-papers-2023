module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, Marek Szykuła, "Reset
   thresholds of transformation monoids", arXiv:2309.08321, https://arxiv.org/abs/2309.08321,
   DOI: https://doi.org/10.1007/s10559-024-00660-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Papers.arxiv_2309_08321.Primitive

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith

/-!
# Symmetric Inverse Monoids and Tight Reset Threshold Bounds

Second part of Section 7 of Rystsov and Szykuła, *Reset thresholds of transformation monoids*
(`arXiv:2309.08321`): the symmetric inverse monoid `I_{n-1}(U)`, commuting-idempotents reset
threshold upper bound (Almeida–Steinberg), Rystsov's automaton `R_n`, the isomorphism
`⟨X_{R_n}⟩ ≃* I_{n-1}(U)` (Eq. (12)), and the tight equality `rt(I_{n-1}(U)) = n(n - 1) / 2`
(Theorem 17).

## Main definitions

- `PartialBij U`: the symmetric inverse monoid `I(U)` of partial bijections on `U`, equipped
  with `MonoidWithZero`, inverse operation `PartialBij.symm`, and commuting idempotents.
- `rystsovSingular`, `rystsovSwap`, `rystsovPermGens`, `rystsovAutomaton`: Rystsov's weakly
  singular automaton `R_n` on `Fin n` (`n > 1`).

## Main results

- `PartialBij.commute_of_isIdempotentElem`: idempotents in `I(U)` commute.
- `resetThreshold_le_of_commuting_idempotents`: every synchronizing automaton on `n` states
  whose transition monoid has commuting idempotents satisfies `rt(A) ≤ n(n - 1) / 2`.
- `rystsovMonoidEquivPartialBij` (Eq. (12)): monoid isomorphism between the transition monoid of
  `R_n` and `PartialBij (Fin (n - 1))`.
- `resetThreshold_rystsovAutomaton`: `rt(R_n) = n(n - 1) / 2` for `n > 1`.
- `monoidResetThreshold_rystsovMonoid` and `zeroResetThreshold_partialBij` (Theorem 17):
  `rt(I_{n-1}(U)) = n(n - 1) / 2` for all `n > 1`.
-/

public section

namespace Papers.arxiv_2309_08321

universe u

section SymmetricInverseMonoid

/-- A partial bijection on a set `U` (an element of the symmetric inverse monoid `I(U)`),
represented by `toFun : U → Option U` injective on defined outputs. -/
@[ext]
structure PartialBij (U : Type u) where
  /-- Partial application returning `some v` if defined and `none` otherwise. -/
  toFun : U → Option U
  /-- Injectivity on defined values. -/
  inj' : ∀ ⦃a b c : U⦄, toFun a = some c → toFun b = some c → a = b

namespace PartialBij

/-- Pointwise extensionality for partial bijections. -/
theorem ext_toFun {U : Type u} {α β : PartialBij U} (h : ∀ u, α.toFun u = β.toFun u) :
    α = β :=
  PartialBij.ext (funext h)

/-- Identity partial bijection on `U`. -/
@[expose]
def one (U : Type u) : PartialBij U where
  toFun := some
  inj' _ _ _ ha hb := Option.some.inj (ha.trans hb.symm)

/-- Empty partial bijection (zero element of `I(U)`). -/
@[expose]
def zero (U : Type u) : PartialBij U where
  toFun _ := none
  inj' _ _ _ ha _ := nomatch ha

/-- Right relational composition `(α * β)(u) = β(α(u))` of partial bijections (Eq. (12)). -/
@[expose]
def mul {U : Type u} (α β : PartialBij U) : PartialBij U where
  toFun u := (α.toFun u).bind β.toFun
  inj' a b c ha hb := by
    cases hαa : α.toFun a with
    | none =>
      simp only [hαa, Option.bind_none] at ha
      exact nomatch ha
    | some x =>
      cases hαb : α.toFun b with
      | none =>
        simp only [hαb, Option.bind_none] at hb
        exact nomatch hb
      | some y =>
        simp only [hαa, Option.bind_some] at ha
        simp only [hαb, Option.bind_some] at hb
        have hxy : x = y := β.inj' ha hb
        subst hxy
        exact α.inj' hαa hαb

instance instMonoidWithZero (U : Type u) : MonoidWithZero (PartialBij U) where
  one := one U
  zero := zero U
  mul := mul
  one_mul α := ext_toFun fun _ ↦ rfl
  mul_one α := ext_toFun fun u ↦ by
    change (α.toFun u).bind some = α.toFun u
    cases α.toFun u <;> rfl
  mul_assoc α β γ := ext_toFun fun u ↦ by
    change ((α.toFun u).bind β.toFun).bind γ.toFun =
      (α.toFun u).bind (fun x ↦ (β.toFun x).bind γ.toFun)
    cases α.toFun u <;> rfl
  zero_mul α := ext_toFun fun _ ↦ rfl
  mul_zero α := ext_toFun fun u ↦ by
    change (α.toFun u).bind (fun _ ↦ none) = none
    cases α.toFun u <;> rfl

@[simp]
theorem one_toFun {U : Type u} (u : U) : (1 : PartialBij U).toFun u = some u := by
  rfl

@[simp]
theorem zero_toFun {U : Type u} (u : U) : (0 : PartialBij U).toFun u = none := by
  rfl

@[simp]
theorem mul_toFun {U : Type u} (α β : PartialBij U) (u : U) :
    (α * β).toFun u = (α.toFun u).bind β.toFun := by
  rfl

instance instFinite {U : Type u} [Finite U] : Finite (PartialBij U) :=
  Finite.of_injective PartialBij.toFun fun _ _ h ↦ PartialBij.ext h

/-- The domain of a partial bijection `α`. -/
def dom {U : Type u} (α : PartialBij U) : Set U :=
  { u : U | (α.toFun u).isSome }

/-- The image (codomain) of a partial bijection `α`. -/
def im {U : Type u} (α : PartialBij U) : Set U :=
  { v : U | ∃ u : U, α.toFun u = some v }

/-- The inverse partial bijection `α⁻¹` in the inverse semigroup `I(U)`. -/
noncomputable def symm {U : Type u} (α : PartialBij U) : PartialBij U where
  toFun v := by
    classical
    exact if h : ∃ u : U, α.toFun u = some v then some h.choose else none
  inj' a b c ha hb := by
    classical
    by_cases h1 : ∃ u : U, α.toFun u = some a
    · by_cases h2 : ∃ u : U, α.toFun u = some b
      · simp only [h1, ↓reduceDIte] at ha
        simp only [h2, ↓reduceDIte] at hb
        have h1c : h1.choose = c := Option.some.inj ha
        have h2c : h2.choose = c := Option.some.inj hb
        have hfa : α.toFun c = some a := h1c ▸ h1.choose_spec
        have hfb : α.toFun c = some b := h2c ▸ h2.choose_spec
        exact Option.some.inj (hfa.symm.trans hfb)
      · simp only [h2, ↓reduceDIte] at hb
        exact nomatch hb
    · simp only [h1, ↓reduceDIte] at ha
      exact nomatch ha

theorem symm_toFun_eq_some_iff {U : Type u} (α : PartialBij U) {u v : U} :
    α.symm.toFun v = some u ↔ α.toFun u = some v := by
  classical
  change (if h : ∃ x : U, α.toFun x = some v then some h.choose else none) = some u ↔ _
  constructor
  · intro h
    by_cases hex : ∃ x : U, α.toFun x = some v
    · simp only [hex, ↓reduceDIte] at h
      exact (Option.some.inj h) ▸ hex.choose_spec
    · simp only [hex, ↓reduceDIte] at h
      exact nomatch h
  · intro huv
    have hex : ∃ x : U, α.toFun x = some v := ⟨u, huv⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg some (α.inj' hex.choose_spec huv)

/-- Inverse semigroup law `α * α⁻¹ * α = α`. -/
theorem mul_symm_mul {U : Type u} (α : PartialBij U) :
    α * α.symm * α = α := by
  refine ext_toFun fun u ↦ ?_
  rw [mul_toFun, mul_toFun]
  cases h : α.toFun u with
  | none => rfl
  | some v =>
    rw [Option.bind_some, (symm_toFun_eq_some_iff α).mpr h, Option.bind_some, h]

/-- Inverse semigroup law `α⁻¹ * α * α⁻¹ = α⁻¹`. -/
theorem symm_mul_symm {U : Type u} (α : PartialBij U) :
    α.symm * α * α.symm = α.symm := by
  refine ext_toFun fun v ↦ ?_
  rw [mul_toFun, mul_toFun]
  cases h : α.symm.toFun v with
  | none => rfl
  | some u =>
    rw [Option.bind_some, (symm_toFun_eq_some_iff α).mp h, Option.bind_some, h]

/-- An element of `I(U)` is idempotent iff it acts as the identity on its domain. -/
theorem isIdempotentElem_iff {U : Type u} {e : PartialBij U} :
    IsIdempotentElem e ↔ ∀ u v : U, e.toFun u = some v → v = u := by
  constructor
  · intro he u v huv
    have hmul : (e * e).toFun u = e.toFun u := congrArg (fun x : PartialBij U ↦ x.toFun u) he
    rw [mul_toFun, huv, Option.bind_some] at hmul
    exact e.inj' hmul huv
  · intro hfix
    refine ext_toFun fun u ↦ ?_
    rw [mul_toFun]
    cases h : e.toFun u with
    | none => rfl
    | some v =>
      have hv : v = u := hfix u v h
      subst hv
      rw [Option.bind_some, h]

/-- Idempotents in the symmetric inverse monoid `I(U)` commute (Section 7). -/
theorem commute_of_isIdempotentElem {U : Type u} {e₁ e₂ : PartialBij U}
    (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂) :
    Commute e₁ e₂ := by
  rw [Commute, SemiconjBy]
  have hf₁ := isIdempotentElem_iff.mp h₁
  have hf₂ := isIdempotentElem_iff.mp h₂
  refine ext_toFun fun u ↦ ?_
  rw [mul_toFun, mul_toFun]
  cases h1u : e₁.toFun u with
  | none =>
    cases h2u : e₂.toFun u with
    | none => rfl
    | some v =>
      have hv : v = u := hf₂ u v h2u
      rw [Option.bind_none, Option.bind_some, hv, h1u]
  | some v =>
    have hv : v = u := hf₁ u v h1u
    cases h2u : e₂.toFun u with
    | none => rw [Option.bind_some, Option.bind_none, hv, h2u]
    | some w =>
      have hw : w = u := hf₂ u w h2u
      rw [Option.bind_some, Option.bind_some, hv, hw, h2u, h1u, hv, hw]

end PartialBij

end SymmetricInverseMonoid

section CommutingIdempotentsBound

/-- A synchronizing transformation monoid whose idempotents commute has a sink state `z`
fixed by all elements of `M` and attained by the unique constant map in `M`. -/
theorem exists_sink_of_commuting_idempotents {S : Type u}
    {M : Submonoid (Transform S)} (hsync : IsSynchronizing M)
    (hcomm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, IsIdempotentElem e₁ → IsIdempotentElem e₂ → Commute e₁ e₂) :
    ∃ z : S, (∀ f ∈ M, eval f z = z) ∧ (∀ c ∈ M, IsConstant c → ∀ s : S, eval c s = z) := by
  obtain ⟨c₀, hc₀M, hc₀_const⟩ := isSynchronizing_iff.mp hsync
  obtain ⟨z, hz⟩ := isConstant_iff.mp hc₀_const
  have isIdem_const : ∀ c : Transform S, IsConstant c → IsIdempotentElem c := by
    intro c hc
    obtain ⟨w, hw⟩ := isConstant_iff.mp hc
    exact transform_ext fun s ↦ by rw [eval_mul, hw s, hw w]
  have hc₀_idem : IsIdempotentElem c₀ := isIdem_const c₀ hc₀_const
  have hfix : ∀ f ∈ M, eval f z = z := by
    intro f hfM
    have hcf_const : IsConstant (c₀ * f) := isConstant_mul_left hc₀_const
    have hcf_idem : IsIdempotentElem (c₀ * f) := isIdem_const (c₀ * f) hcf_const
    have hcm := hcomm c₀ hc₀M (c₀ * f) (M.mul_mem hc₀M hfM) hc₀_idem hcf_idem
    have heval := congrArg (fun g : Transform S ↦ eval g z) hcm
    simp only [eval_mul, hz] at heval
    exact heval
  refine ⟨z, hfix, fun c hcM hc_const s ↦ ?_⟩
  obtain ⟨w, hw⟩ := isConstant_iff.mp hc_const
  rw [hw s, ← hw z, hfix c hcM]

/-- Upper bound `rt(A) ≤ n(n - 1) / 2` for any finite automaton `A = (S, X)` admitting a sink
state `z` reachable from every state. -/
theorem resetThreshold_le_of_sink {S : Type u} [Finite S]
    {A : MonoidalAutomaton S} {z : S}
    (hsink : ∀ f ∈ A.transitionMonoid, eval f z = z)
    (hreach : ∀ s : S, ∃ f ∈ A.transitionMonoid, eval f s = z) :
    resetThreshold A ≤ Nat.card S * (Nat.card S - 1) / 2 := by
  classical
  have hdist_ex : ∀ s : S, ∃ d : ℕ, ∃ w : List (Transform S),
      (∀ x ∈ w, x ∈ A.generators) ∧ eval w.prod s = z ∧ w.length = d := by
    intro s
    obtain ⟨f, hfM, hfs⟩ := hreach s
    obtain ⟨w, hwX, rfl, _⟩ := exists_list_of_mem_closure hfM
    exact ⟨w.length, w, hwX, hfs, rfl⟩
  let dist : S → ℕ := fun s ↦ Nat.find (hdist_ex s)
  have hdist_spec : ∀ s : S, ∃ w : List (Transform S),
      (∀ x ∈ w, x ∈ A.generators) ∧ eval w.prod s = z ∧ w.length = dist s :=
    fun s ↦ Nat.find_spec (hdist_ex s)
  have hdist_min : ∀ s : S, ∀ w : List (Transform S),
      (∀ x ∈ w, x ∈ A.generators) → eval w.prod s = z → dist s ≤ w.length :=
    fun s w hwX hws ↦ Nat.find_min' (hdist_ex s) ⟨w, hwX, hws, rfl⟩
  have hdist_zero : dist z = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact hdist_min z [] (fun _ h ↦ False.elim (List.not_mem_nil h)) (eval_one z)
  have hdist_pos_of_ne : ∀ s : S, s ≠ z → 0 < dist s := by
    intro s hne
    obtain ⟨w, _, hws, hwlen⟩ := hdist_spec s
    rcases w with _ | ⟨a, t⟩
    · rw [List.prod_nil, eval_one] at hws
      exact absurd hws hne
    · simp only [List.length_cons] at hwlen
      omega
  have hdist_intermediate : ∀ s : S, ∀ j : ℕ, j ≤ dist s → ∃ v : S, dist v = j := by
    intro s j hj
    obtain ⟨w, hwX, hws, hwlen⟩ := hdist_spec s
    set k := dist s - j
    set v := eval (w.take k).prod s
    have hdropX : ∀ x ∈ w.drop k, x ∈ A.generators :=
      fun x hx ↦ hwX x (List.mem_of_mem_drop hx)
    have htakeX : ∀ x ∈ w.take k, x ∈ A.generators :=
      fun x hx ↦ hwX x (List.mem_of_mem_take hx)
    have hdrop_eval : eval (w.drop k).prod v = z := by
      have hsplit : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
      rw [← hws]
      conv_rhs => rw [hsplit, List.prod_append, eval_mul]
    have hle : dist v ≤ j := by
      have h1 := hdist_min v (w.drop k) hdropX hdrop_eval
      simp only [List.length_drop, hwlen] at h1
      omega
    have hge : j ≤ dist v := by
      obtain ⟨u, huX, huv, hulen⟩ := hdist_spec v
      have hcatX : ∀ x ∈ w.take k ++ u, x ∈ A.generators := by
        intro x hx
        rw [List.mem_append] at hx
        exact hx.elim (htakeX x) (huX x)
      have hcat_eval : eval (w.take k ++ u).prod s = z := by
        rw [List.prod_append, eval_mul]
        exact huv
      have h1 := hdist_min s (w.take k ++ u) hcatX hcat_eval
      have hk_le : k ≤ w.length := by omega
      simp only [List.length_append, List.length_take, Nat.min_eq_left hk_le, hulen] at h1
      omega
    exact ⟨v, le_antisymm hle hge⟩
  have hstep : ∀ T : Set S, z ∈ T → 2 ≤ T.ncard →
      ∃ u ∈ A.transitionMonoid,
        wordLength A.generators u ≤ Nat.card S - T.ncard + 1 ∧
        z ∈ eval u '' T ∧ (eval u '' T).ncard < T.ncard := by
    intro T hzT hT2
    have hne : (T \ {z}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      have h := Set.ncard_sdiff_singleton_add_one hzT (Set.toFinite T)
      omega
    have hfin := Set.toFinite (T \ {z})
    obtain ⟨s, hs_mem, hs_min⟩ :=
      Finset.exists_min_image hfin.toFinset dist ((Set.Finite.toFinset_nonempty hfin).mpr hne)
    rw [Set.Finite.mem_toFinset] at hs_mem
    have hsT : s ∈ T := hs_mem.1
    have hsz : s ≠ z := hs_mem.2
    have hr_pos : 0 < dist s := hdist_pos_of_ne s hsz
    have hr_le : dist s ≤ Nat.card S - T.ncard + 1 := by
      let f : Fin (dist s - 1) → S := fun i ↦
        (hdist_intermediate s (i.val + 1) (by omega)).choose
      have hf_dist : ∀ i : Fin (dist s - 1), dist (f i) = i.val + 1 :=
        fun i ↦ (hdist_intermediate s (i.val + 1) (by omega)).choose_spec
      have hf_inj : Function.Injective f := by
        intro i j hij
        have h := congrArg dist hij
        rw [hf_dist i, hf_dist j] at h
        exact Fin.ext (by omega)
      have hf_out : Set.range f ⊆ Tᶜ := by
        rintro x ⟨i, rfl⟩
        intro hxT
        by_cases hxz : f i = z
        · have hd := hf_dist i
          rw [hxz, hdist_zero] at hd
          omega
        · have hmem : f i ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr ⟨hxT, hxz⟩
          have hle := hs_min (f i) hmem
          have hd := hf_dist i
          omega
      have hrange_card : (Set.range f).ncard = dist s - 1 := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_fin]
      have hcompl_card : Tᶜ.ncard + T.ncard = Nat.card S := by
        have h := Set.ncard_add_ncard_compl T
        omega
      have hle_compl : (Set.range f).ncard ≤ Tᶜ.ncard :=
        Set.ncard_le_ncard hf_out (Set.toFinite _)
      omega
    obtain ⟨w, hwX, hws, hwlen⟩ := hdist_spec s
    have huM : w.prod ∈ A.transitionMonoid := mem_closure_iff_exists_list.mpr ⟨w, hwX, rfl⟩
    have hulen : wordLength A.generators w.prod ≤ Nat.card S - T.ncard + 1 := by
      have h1 := wordLength_le_length hwX
      omega
    have hz_im : z ∈ eval w.prod '' T := ⟨z, hzT, hsink w.prod huM⟩
    have him_sub : eval w.prod '' T ⊆ eval w.prod '' (T \ {s}) := by
      rintro y ⟨x, hxT, rfl⟩
      by_cases hxs : x = s
      · subst hxs
        exact ⟨z, ⟨hzT, Ne.symm hsz⟩, (hsink w.prod huM).trans hws.symm⟩
      · exact ⟨x, ⟨hxT, hxs⟩, rfl⟩
    have him_lt : (eval w.prod '' T).ncard < T.ncard := by
      calc
        (eval w.prod '' T).ncard ≤ (eval w.prod '' (T \ {s})).ncard :=
            Set.ncard_le_ncard him_sub (Set.toFinite _)
        _ ≤ (T \ {s}).ncard := Set.ncard_image_le (Set.toFinite _)
        _ < T.ncard := Set.ncard_sdiff_singleton_lt_of_mem hsT (Set.toFinite T)
    exact ⟨w.prod, huM, hulen, hz_im, him_lt⟩
  have hind : ∀ m : ℕ, ∀ T : Set S, z ∈ T → T.ncard = m →
      ∃ f ∈ A.transitionMonoid,
        (∀ t ∈ T, eval f t = z) ∧
        wordLength A.generators f ≤ ∑ k ∈ Finset.Ico (Nat.card S - m + 1) (Nat.card S), k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro T hzT hTm
      have hm_pos : 1 ≤ m := by
        rw [← hTm]
        exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite T)).mpr ⟨z, hzT⟩)
      have hm_le : m ≤ Nat.card S := hTm ▸ Set.ncard_le_card T
      by_cases hm1 : m = 1
      · refine ⟨1, A.transitionMonoid.one_mem, fun t htT ↦ ?_, by
          rw [wordLength_one]; exact Nat.zero_le _⟩
        rw [eval_one]
        by_contra htz
        have hpair : ({t, z} : Set S) ⊆ T := by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact htT
          · exact hzT
        have h2 := Set.ncard_le_ncard hpair (Set.toFinite T)
        rw [Set.ncard_pair htz] at h2
        omega
      · obtain ⟨u, huM, hulen, hz_im, him_lt⟩ := hstep T hzT (by omega)
        set T' := eval u '' T
        set m' := T'.ncard
        have hm'_lt : m' < m := by omega
        obtain ⟨g, hgM, hgz, hglen⟩ := ih m' hm'_lt T' hz_im rfl
        refine ⟨u * g, A.transitionMonoid.mul_mem huM hgM, fun t htT ↦ ?_, ?_⟩
        · rw [eval_mul]
          exact hgz (eval u t) ⟨t, htT, rfl⟩
        · have hsub_ico : Finset.Ico (Nat.card S - m' + 1) (Nat.card S) ⊆
              Finset.Ico (Nat.card S - m + 2) (Nat.card S) := by
            intro k hk
            rw [Finset.mem_Ico] at hk ⊢
            omega
          have hsum_le : ∑ k ∈ Finset.Ico (Nat.card S - m' + 1) (Nat.card S), k ≤
              ∑ k ∈ Finset.Ico (Nat.card S - m + 2) (Nat.card S), k :=
            Finset.sum_le_sum_of_subset hsub_ico
          have hico_split :
              ∑ k ∈ Finset.Ico (Nat.card S - m + 1) (Nat.card S), k =
                (Nat.card S - m + 1) + ∑ k ∈ Finset.Ico (Nat.card S - m + 2) (Nat.card S), k := by
            have hlt_n : Nat.card S - m + 1 < Nat.card S := by omega
            have := Finset.sum_eq_sum_Ico_succ_bot hlt_n (fun k : ℕ ↦ k)
            simpa only [show Nat.card S - m + 1 + 1 = Nat.card S - m + 2 by omega] using this
          have hmul_len := wordLength_mul_le huM hgM
          omega
  obtain ⟨c, hcM, hcz, hclen⟩ := hind (Nat.card S) Set.univ (Set.mem_univ z) (Set.ncard_univ S)
  have hc_const : IsConstant c := isConstant_iff.mpr ⟨z, fun s ↦ hcz s (Set.mem_univ s)⟩
  have hsum_eq : ∑ k ∈ Finset.Ico (Nat.card S - Nat.card S + 1) (Nat.card S), k =
      Nat.card S * (Nat.card S - 1) / 2 := by
    rw [Nat.sub_self, zero_add]
    have hrange : ∑ k ∈ Finset.range (Nat.card S), k = Nat.card S * (Nat.card S - 1) / 2 :=
      Finset.sum_range_id (Nat.card S)
    rw [← hrange]
    by_cases h0 : Nat.card S = 0
    · simp only [h0, Finset.Ico_eq_empty_of_le (by omega : 0 ≤ 1), Finset.range_zero,
        Finset.sum_empty]
    · have h1 := Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero h0) (fun k : ℕ ↦ k)
      rw [zero_add, ← Finset.range_eq_Ico] at h1
      exact h1.symm
  calc
    resetThreshold A ≤ wordLength A.generators c := resetThreshold_le hcM hc_const
    _ ≤ ∑ k ∈ Finset.Ico (Nat.card S - Nat.card S + 1) (Nat.card S), k := hclen
    _ = Nat.card S * (Nat.card S - 1) / 2 := hsum_eq

/-- Almeida–Steinberg upper bound (cited as [3] in Section 7, proved unconditionally here):
every synchronizing automaton `A = (S, X)` on `n` states whose transition monoid has commuting
idempotents satisfies `rt(A) ≤ n(n - 1) / 2`. -/
theorem resetThreshold_le_of_commuting_idempotents {S : Type u} [Finite S]
    {A : MonoidalAutomaton S} (hsync : A.IsSynchronizing)
    (hcomm : ∀ e₁ ∈ A.transitionMonoid, ∀ e₂ ∈ A.transitionMonoid,
      IsIdempotentElem e₁ → IsIdempotentElem e₂ → Commute e₁ e₂) :
    resetThreshold A ≤ Nat.card S * (Nat.card S - 1) / 2 := by
  obtain ⟨z, hfix, huniq⟩ :=
    exists_sink_of_commuting_idempotents (MonoidalAutomaton.isSynchronizing_iff.mp hsync) hcomm
  obtain ⟨c, hcM, hc_const⟩ :=
    isSynchronizing_iff.mp (MonoidalAutomaton.isSynchronizing_iff.mp hsync)
  exact resetThreshold_le_of_sink hfix fun s ↦ ⟨c, hcM, huniq c hcM hc_const s⟩

end CommutingIdempotentsBound

section RystsovAutomatonAndTheorem17

/-- The simple idempotent generator `x_1 = (0, 0, 2, ..., n - 1)` of Rystsov's automaton `R_n`
on `Fin n` (`n > 1`). -/
def rystsovSingular (n : ℕ) (hn : 1 < n) : Transform (Fin n) :=
  ofFun fun s ↦ if s = ⟨1, hn⟩ then ⟨0, by omega⟩ else s

/-- The adjacent transposition generator `x_{i+2} = (i + 1, i + 2)` of Rystsov's automaton `R_n`
on `Fin n`, indexed by `i : Fin (n - 2)`. -/
def rystsovSwap (n : ℕ) (i : Fin (n - 2)) : Transform (Fin n) :=
  ofFun (Equiv.swap (⟨i.val + 1, by omega⟩ : Fin n) ⟨i.val + 2, by omega⟩)

/-- The permutation generator set `Y = { x_2, ..., x_{n-1} }` of `R_n`. -/
def rystsovPermGens (n : ℕ) : Set (Transform (Fin n)) :=
  Set.range (rystsovSwap n)

/-- Rystsov's weakly singular automaton `R_n = (Fin n, {x_1} ∪ Y)` (Section 7). -/
def rystsovAutomaton (n : ℕ) (hn : 1 < n) : MonoidalAutomaton (Fin n) :=
  ⟨insert (rystsovSingular n hn) (rystsovPermGens n)⟩

private theorem eval_rystsovSingular_zero {n : ℕ} (hn : 1 < n) :
    eval (rystsovSingular n hn) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [rystsovSingular, eval_ofFun]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp [Fin.ext_iff]
  simp only [h01, ↓reduceIte]

private theorem eval_rystsovSwap_zero {n : ℕ} (i : Fin (n - 2)) :
    eval (rystsovSwap n i) ⟨0, by have := i.isLt; omega⟩ = ⟨0, by have := i.isLt; omega⟩ := by
  rw [rystsovSwap, eval_ofFun]
  have h1 : (⟨0, by have := i.isLt; omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
    simp [Fin.ext_iff]
  have h2 : (⟨0, by have := i.isLt; omega⟩ : Fin n) ≠ ⟨i.val + 2, by omega⟩ := by
    simp [Fin.ext_iff]
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private theorem eval_rystsov_zero_and_inj {n : ℕ} (hn : 1 < n) {f : Transform (Fin n)}
    (hf : f ∈ (rystsovAutomaton n hn).transitionMonoid) :
    eval f ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ a b : Fin n, eval f a = eval f b → eval f a ≠ ⟨0, by omega⟩ → a = b := by
  refine Submonoid.closure_induction ?_ ?_ ?_ hf
  · intro x hx
    rcases hx with rfl | ⟨i, rfl⟩
    · refine ⟨eval_rystsovSingular_zero hn, fun a b hab ha0 ↦ ?_⟩
      simp only [rystsovSingular, eval_ofFun] at hab ha0
      by_cases ha1 : a = ⟨1, hn⟩
      · simp only [ha1, ↓reduceIte] at ha0
        exact absurd rfl ha0
      · by_cases hb1 : b = ⟨1, hn⟩
        · simp only [ha1, hb1, ↓reduceIte] at hab ha0
          exact absurd hab ha0
        · simp only [ha1, hb1, ↓reduceIte] at hab
          exact hab
    · refine ⟨eval_rystsovSwap_zero i, fun a b hab _ ↦ ?_⟩
      simp only [rystsovSwap, eval_ofFun] at hab
      exact (Equiv.swap _ _).injective hab
  · exact ⟨eval_one _, fun a b hab _ ↦ by simpa only [eval_one] using hab⟩
  · rintro f g _ _ ⟨hf0, hfinj⟩ ⟨hg0, hginj⟩
    refine ⟨by rw [eval_mul, hf0, hg0], fun a b hab ha0 ↦ ?_⟩
    simp only [eval_mul] at hab ha0
    have hfa_fb : eval f a = eval f b := hginj _ _ hab ha0
    have hfa0 : eval f a ≠ ⟨0, by omega⟩ := fun h ↦ ha0 (by rw [h, hg0])
    exact hfinj a b hfa_fb hfa0

/-- Embed a permutation `σ` of `Fin (n - 1)` into `Transform (Fin n)` fixing `0`. -/
private def liftPermToFin (n : ℕ) (hn : 1 < n) (σ : Equiv.Perm (Fin (n - 1))) :
    Transform (Fin n) :=
  ofFun fun s ↦
    if h : s.val = 0 then ⟨0, by omega⟩
    else ⟨(σ ⟨s.val - 1, by omega⟩).val + 1, by omega⟩

private theorem eval_liftPermToFin_zero {n : ℕ} (hn : 1 < n) (σ : Equiv.Perm (Fin (n - 1))) :
    eval (liftPermToFin n hn σ) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  simp only [liftPermToFin, eval_ofFun, ↓reduceDIte]

private theorem eval_liftPermToFin_succ {n : ℕ} (hn : 1 < n) (σ : Equiv.Perm (Fin (n - 1)))
    (j : Fin (n - 1)) :
    eval (liftPermToFin n hn σ) ⟨j.val + 1, by omega⟩ = ⟨(σ j).val + 1, by omega⟩ := by
  have hne : j.val + 1 ≠ 0 := by omega
  simp only [liftPermToFin, eval_ofFun, hne, ↓reduceDIte, Nat.add_sub_cancel]

private theorem liftPermToFin_one {n : ℕ} (hn : 1 < n) :
    liftPermToFin n hn 1 = 1 := by
  refine transform_ext fun s ↦ ?_
  rw [liftPermToFin, eval_ofFun, eval_one]
  split_ifs with h
  · exact Fin.ext h.symm
  · ext
    simp only [Equiv.Perm.coe_one, id_eq]
    omega

private theorem liftPermToFin_mul {n : ℕ} (hn : 1 < n) (σ τ : Equiv.Perm (Fin (n - 1))) :
    liftPermToFin n hn (τ * σ) = liftPermToFin n hn σ * liftPermToFin n hn τ := by
  refine transform_ext fun s ↦ ?_
  by_cases hs : s.val = 0
  · have hs0 : s = ⟨0, by omega⟩ := Fin.ext hs
    rw [hs0, eval_mul, eval_liftPermToFin_zero, eval_liftPermToFin_zero, eval_liftPermToFin_zero]
  · set j : Fin (n - 1) := ⟨s.val - 1, by omega⟩
    have hsj : s = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp only [j]; omega)
    rw [hsj, eval_mul, eval_liftPermToFin_succ, eval_liftPermToFin_succ, eval_liftPermToFin_succ]
    rfl

private theorem liftPermToFin_mem_closure {n : ℕ} (hn : 1 < n) (σ : Equiv.Perm (Fin (n - 1))) :
    liftPermToFin n hn σ ∈ Submonoid.closure (rystsovPermGens n) := by
  by_cases hn2 : n = 2
  · subst hn2
    have hσ1 : σ = 1 := by
      ext x
      have hx := x.isLt
      have hσx := (σ x).isLt
      omega
    rw [hσ1, liftPermToFin_one]
    exact Submonoid.one_mem _
  · set m := n - 2
    have hm_eq : n - 1 = m + 1 := by omega
    let eFin : Fin (n - 1) ≃ Fin (m + 1) := finCongr hm_eq
    let σ' : Equiv.Perm (Fin (m + 1)) := eFin.permCongr σ
    have hmem : σ' ∈ Submonoid.closure
        (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ m]
      trivial
    obtain ⟨w, hw, hwprod⟩ := mem_closure_iff_exists_list.mp hmem
    have hlift_list : ∀ l : List (Equiv.Perm (Fin (m + 1))),
        (∀ p ∈ l, p ∈ Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) →
        liftPermToFin n hn (eFin.symm.permCongr l.prod) ∈
          Submonoid.closure (rystsovPermGens n) := by
      intro l hl
      induction l with
      | nil =>
        have h1 : eFin.symm.permCongr (1 : Equiv.Perm (Fin (m + 1))) = 1 := by
          ext j
          simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.coe_one, id_eq,
            Equiv.symm_apply_apply]
        rw [List.prod_nil, h1, liftPermToFin_one]
        exact Submonoid.one_mem _
      | cons a t ih =>
        have ha : a ∈ Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ :=
          hl a (List.mem_cons_self ..)
        have ht : ∀ p ∈ t, p ∈ Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ :=
          fun p hp ↦ hl p (List.mem_cons_of_mem a hp)
        have hmul_congr : eFin.symm.permCongr (a * t.prod) =
            eFin.symm.permCongr a * eFin.symm.permCongr t.prod := by
          ext j
          simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.coe_mul,
            Function.comp_apply, Equiv.apply_symm_apply]
        rw [List.prod_cons, hmul_congr, liftPermToFin_mul]
        refine Submonoid.mul_mem _ (ih ht) ?_
        obtain ⟨i, rfl⟩ := ha
        have hswap_eq : liftPermToFin n hn (eFin.symm.permCongr (Equiv.swap i.castSucc i.succ)) =
            rystsovSwap n i := by
          refine transform_ext fun s ↦ ?_
          by_cases hs0 : s.val = 0
          · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
            rw [hs_eq, eval_liftPermToFin_zero, eval_rystsovSwap_zero]
          · set idx : Fin (n - 1) := ⟨s.val - 1, by omega⟩
            have hs_idx : s = ⟨idx.val + 1, by omega⟩ := Fin.ext (by simp only [idx]; omega)
            rw [hs_idx, eval_liftPermToFin_succ, rystsovSwap, eval_ofFun]
            by_cases hs1 : idx.val = i.val
            · have harg : eFin idx = i.castSucc := by
                ext
                simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
                exact hs1
              have hres : (eFin.symm.permCongr (Equiv.swap i.castSucc i.succ)) idx =
                  eFin.symm i.succ := by
                rw [Equiv.permCongr_apply, Equiv.symm_symm, harg, Equiv.swap_apply_left]
              have hlhs : (⟨idx.val + 1, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ :=
                Fin.ext (by simp only; omega)
              rw [hlhs, Equiv.swap_apply_left]
              apply Fin.ext
              change ((eFin.symm.permCongr (Equiv.swap i.castSucc i.succ)) idx).val + 1 = i.val + 2
              rw [hres]
              simp only [eFin, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ]
            · by_cases hs2 : idx.val = i.val + 1
              · have harg : eFin idx = i.succ := by
                  ext
                  simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_succ]
                  exact hs2
                have hres : (eFin.symm.permCongr (Equiv.swap i.castSucc i.succ)) idx =
                    eFin.symm i.castSucc := by
                  rw [Equiv.permCongr_apply, Equiv.symm_symm, harg, Equiv.swap_apply_right]
                have hlhs : (⟨idx.val + 1, by omega⟩ : Fin n) = ⟨i.val + 2, by omega⟩ :=
                  Fin.ext (by simp only; omega)
                rw [hlhs, Equiv.swap_apply_right]
                apply Fin.ext
                change ((eFin.symm.permCongr (Equiv.swap i.castSucc i.succ)) idx).val + 1 =
                  i.val + 1
                rw [hres]
                simp only [eFin, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
              · have hne1 : (⟨idx.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; simp only at this; omega
                have hne2 : (⟨idx.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val + 2, by omega⟩ := by
                  intro h; have := congrArg Fin.val h; simp only at this; omega
                have ha1 : eFin idx ≠ i.castSucc := by
                  intro h
                  have hv := congrArg Fin.val h
                  simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castSucc] at hv
                  exact hs1 hv
                have ha2 : eFin idx ≠ i.succ := by
                  intro h
                  have hv := congrArg Fin.val h
                  simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_succ] at hv
                  exact hs2 hv
                have hres : (eFin.symm.permCongr (Equiv.swap i.castSucc i.succ)) idx = idx := by
                  rw [Equiv.permCongr_apply, Equiv.symm_symm,
                    Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.symm_apply_apply]
                rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                ext
                simp only [hres]
        rw [hswap_eq]
        exact Submonoid.subset_closure ⟨i, rfl⟩
    have hback : eFin.symm.permCongr w.prod = σ := by
      rw [hwprod]
      ext j
      simp only [σ', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    rw [← hback]
    exact hlift_list w hw

/-- Element `f_k = x_k * ... * x_2 * x_1` in `R_n` sending `k ↦ 0` and fixing `0` and all
`s > k`. -/
private def rystsovStep (n : ℕ) (hn : 1 < n) : (k : ℕ) → k < n → Transform (Fin n)
  | 0, _ => 1
  | 1, _ => rystsovSingular n hn
  | k + 2, hk => rystsovSwap n ⟨k, by omega⟩ * rystsovStep n hn (k + 1) (by omega)

private theorem rystsovStep_mem {n : ℕ} (hn : 1 < n) :
    ∀ (k : ℕ) (hk : k < n), rystsovStep n hn k hk ∈ (rystsovAutomaton n hn).transitionMonoid
  | 0, _ => Submonoid.one_mem _
  | 1, _ => Submonoid.subset_closure (Set.mem_insert _ _)
  | k + 2, hk =>
    Submonoid.mul_mem _
      (Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨⟨k, by omega⟩, rfl⟩))
      (rystsovStep_mem hn (k + 1) (by omega))

private theorem eval_rystsovStep_self {n : ℕ} (hn : 1 < n) :
    ∀ (k : ℕ) (hk : k < n),
      eval (rystsovStep n hn k hk) ⟨k, hk⟩ = ⟨0, by omega⟩
  | 0, _ => eval_one _
  | 1, _ => by simp only [rystsovStep, rystsovSingular, eval_ofFun, ↓reduceIte]
  | k + 2, hk => by
    rw [rystsovStep, eval_mul, rystsovSwap, eval_ofFun, Equiv.swap_apply_right]
    exact eval_rystsovStep_self hn (k + 1) (by omega)

private theorem eval_rystsovStep_zero {n : ℕ} (hn : 1 < n) (k : ℕ) (hk : k < n) :
    eval (rystsovStep n hn k hk) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
  (eval_rystsov_zero_and_inj hn (rystsovStep_mem hn k hk)).1

private theorem eval_rystsovStep_of_gt {n : ℕ} (hn : 1 < n) :
    ∀ (k : ℕ) (hk : k < n) (s : Fin n), k < s.val →
      eval (rystsovStep n hn k hk) s = s
  | 0, _, s, _ => eval_one s
  | 1, _, s, hs => by
    rw [rystsovStep, rystsovSingular, eval_ofFun]
    have hne : s ≠ ⟨1, hn⟩ := fun h ↦ by
      have := congrArg Fin.val h
      simp only at this
      omega
    simp only [hne, ↓reduceIte]
  | k + 2, hk, s, hs => by
    rw [rystsovStep, eval_mul, rystsovSwap, eval_ofFun]
    have hne1 : s ≠ ⟨k + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h
      simp only at this
      omega
    have hne2 : s ≠ ⟨k + 2, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h
      simp only at this
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    exact eval_rystsovStep_of_gt hn (k + 1) (by omega) s (by omega)

/-- Product `f_1 * f_2 * ... * f_k` in `R_n` sending `{0, ..., k} ↦ 0` and fixing all `s > k`. -/
private def rystsovKillPrefix (n : ℕ) (hn : 1 < n) : (k : ℕ) → k < n → Transform (Fin n)
  | 0, _ => 1
  | k + 1, hk => rystsovKillPrefix n hn k (by omega) * rystsovStep n hn (k + 1) hk

private theorem rystsovKillPrefix_mem {n : ℕ} (hn : 1 < n) :
    ∀ (k : ℕ) (hk : k < n),
      rystsovKillPrefix n hn k hk ∈ (rystsovAutomaton n hn).transitionMonoid
  | 0, _ => Submonoid.one_mem _
  | k + 1, hk =>
    Submonoid.mul_mem _ (rystsovKillPrefix_mem hn k (by omega)) (rystsovStep_mem hn (k + 1) hk)

private theorem eval_rystsovKillPrefix_of_gt {n : ℕ} (hn : 1 < n) :
    ∀ (k : ℕ) (hk : k < n) (s : Fin n), k < s.val →
      eval (rystsovKillPrefix n hn k hk) s = s
  | 0, _, s, _ => eval_one s
  | k + 1, hk, s, hs => by
    rw [rystsovKillPrefix, eval_mul,
      eval_rystsovKillPrefix_of_gt hn k (by omega) s (by omega),
      eval_rystsovStep_of_gt hn (k + 1) hk s hs]

private theorem eval_rystsovKillPrefix_of_le {n : ℕ} (hn : 1 < n) :
    ∀ (k : ℕ) (hk : k < n) (s : Fin n), s.val ≤ k →
      eval (rystsovKillPrefix n hn k hk) s = ⟨0, by omega⟩
  | 0, _, s, hs => by
    rw [rystsovKillPrefix, eval_one]
    exact Fin.ext (by simp only; omega)
  | k + 1, hk, s, hs => by
    rw [rystsovKillPrefix, eval_mul]
    by_cases hsk : s.val ≤ k
    · rw [eval_rystsovKillPrefix_of_le hn k (by omega) s hsk,
        eval_rystsovStep_zero hn (k + 1) hk]
    · have hfix := eval_rystsovKillPrefix_of_gt hn k (by omega) s (by omega)
      have hseq : s = ⟨k + 1, hk⟩ := Fin.ext (by simp only; omega)
      rw [hfix, hseq, eval_rystsovStep_self hn (k + 1) hk]

/-- Forward map from `⟨X_{R_n}⟩` to `PartialBij (Fin (n - 1))`. -/
private def rystsovToPartialBij (n : ℕ) (hn : 1 < n)
    (f : ↥(rystsovAutomaton n hn).transitionMonoid) : PartialBij (Fin (n - 1)) where
  toFun j :=
    if h : (eval f.1 ⟨j.val + 1, by omega⟩).val = 0 then none
    else some ⟨(eval f.1 ⟨j.val + 1, by omega⟩).val - 1, by omega⟩
  inj' a b c ha hb := by
    by_cases ha0 : (eval f.1 ⟨a.val + 1, by omega⟩).val = 0
    · simp only [ha0, ↓reduceDIte] at ha
      exact nomatch ha
    · by_cases hb0 : (eval f.1 ⟨b.val + 1, by omega⟩).val = 0
      · simp only [hb0, ↓reduceDIte] at hb
        exact nomatch hb
      · simp only [ha0, ↓reduceDIte] at ha
        simp only [hb0, ↓reduceDIte] at hb
        have hc1 := congrArg Fin.val (Option.some.inj ha)
        have hc2 := congrArg Fin.val (Option.some.inj hb)
        simp only at hc1 hc2
        have heq : eval f.1 ⟨a.val + 1, by omega⟩ = eval f.1 ⟨b.val + 1, by omega⟩ :=
          Fin.ext (by omega)
        have hne : eval f.1 ⟨a.val + 1, by omega⟩ ≠ ⟨0, by omega⟩ :=
          fun h ↦ ha0 (congrArg Fin.val h)
        have hab := (eval_rystsov_zero_and_inj hn f.2).2 _ _ heq hne
        have hv := congrArg Fin.val hab
        simp only at hv
        exact Fin.ext (by omega)

/-- Equation (12): monoid isomorphism between the transition monoid of Rystsov's automaton `R_n`
and the symmetric inverse monoid `I_{n-1}(Fin (n - 1))` for all `n > 1`. -/
noncomputable def rystsovMonoidEquivPartialBij (n : ℕ) (hn : 1 < n) :
    ↥(rystsovAutomaton n hn).transitionMonoid ≃* PartialBij (Fin (n - 1)) := by
  classical
  let φ : ↥(rystsovAutomaton n hn).transitionMonoid →* PartialBij (Fin (n - 1)) :=
    { toFun := rystsovToPartialBij n hn
      map_one' := PartialBij.ext_toFun fun j ↦ by
        rw [PartialBij.one_toFun]
        have hne : (eval (1 : Transform (Fin n)) ⟨j.val + 1, by omega⟩).val ≠ 0 := by
          rw [eval_one]
          simp only
          omega
        change (if h : (eval (1 : Transform (Fin n)) ⟨j.val + 1, by omega⟩).val = 0 then none
          else some ⟨(eval (1 : Transform (Fin n)) ⟨j.val + 1, by omega⟩).val - 1, by omega⟩) =
          some j
        simp only [hne, ↓reduceDIte]
        congr 1
        apply Fin.ext
        change (eval (1 : Transform (Fin n)) ⟨j.val + 1, by omega⟩).val - 1 = j.val
        rw [eval_one]
        simp only
        omega
      map_mul' := fun f g ↦ PartialBij.ext_toFun fun j ↦ by
        rw [PartialBij.mul_toFun]
        change (if h : (eval (f.1 * g.1) ⟨j.val + 1, by omega⟩).val = 0 then none
          else some (⟨(eval (f.1 * g.1) ⟨j.val + 1, by omega⟩).val - 1, by omega⟩ :
            Fin (n - 1))) =
          (if h : (eval f.1 ⟨j.val + 1, by omega⟩).val = 0 then none
            else some (⟨(eval f.1 ⟨j.val + 1, by omega⟩).val - 1, by omega⟩ :
              Fin (n - 1))).bind (rystsovToPartialBij n hn g).toFun
        by_cases hfj : (eval f.1 ⟨j.val + 1, by omega⟩).val = 0
        · simp only [hfj, ↓reduceDIte, Option.bind_none]
          have hf0 : eval f.1 ⟨j.val + 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hfj
          have hfg0 : (eval (f.1 * g.1) ⟨j.val + 1, by omega⟩).val = 0 := by
            rw [eval_mul, hf0, (eval_rystsov_zero_and_inj hn g.2).1]
          simp only [hfg0, ↓reduceDIte]
        · simp only [hfj, ↓reduceDIte, Option.bind_some]
          have harg : (⟨(eval f.1 ⟨j.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin n) =
              eval f.1 ⟨j.val + 1, by omega⟩ := Fin.ext (by simp only; omega)
          dsimp only [rystsovToPartialBij]
          simp only [eval_mul, harg] }
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro f g hfg
      apply Subtype.ext
      refine transform_ext fun s ↦ ?_
      by_cases hs0 : s.val = 0
      · have hs : s = ⟨0, by omega⟩ := Fin.ext hs0
        rw [hs, (eval_rystsov_zero_and_inj hn f.2).1, (eval_rystsov_zero_and_inj hn g.2).1]
      · set j : Fin (n - 1) := ⟨s.val - 1, by omega⟩
        have hsj : s = ⟨j.val + 1, by omega⟩ := Fin.ext (by simp only [j]; omega)
        rw [hsj]
        have hfun : (rystsovToPartialBij n hn f).toFun j = (rystsovToPartialBij n hn g).toFun j :=
          congrArg (fun α : PartialBij (Fin (n - 1)) ↦ α.toFun j) hfg
        change (if h : (eval f.1 ⟨j.val + 1, by omega⟩).val = 0 then none
          else some (⟨(eval f.1 ⟨j.val + 1, by omega⟩).val - 1, by omega⟩ : Fin (n - 1))) =
          (if h : (eval g.1 ⟨j.val + 1, by omega⟩).val = 0 then none
            else some (⟨(eval g.1 ⟨j.val + 1, by omega⟩).val - 1, by omega⟩ : Fin (n - 1)))
          at hfun
        by_cases hf0 : (eval f.1 ⟨j.val + 1, by omega⟩).val = 0
        · simp only [hf0, ↓reduceDIte] at hfun
          by_cases hg0 : (eval g.1 ⟨j.val + 1, by omega⟩).val = 0
          · exact Fin.ext (hf0.trans hg0.symm)
          · simp only [hg0, ↓reduceDIte] at hfun
            exact nomatch hfun
        · simp only [hf0, ↓reduceDIte] at hfun
          by_cases hg0 : (eval g.1 ⟨j.val + 1, by omega⟩).val = 0
          · simp only [hg0, ↓reduceDIte] at hfun
            exact nomatch hfun
          · simp only [hg0, ↓reduceDIte] at hfun
            have hv := congrArg Fin.val (Option.some.inj hfun)
            simp only at hv
            exact Fin.ext (by omega)
    · intro α
      set D : Finset (Fin (n - 1)) := Finset.univ.filter fun u ↦ (α.toFun u).isSome
      set C : Finset (Fin (n - 1)) := Dᶜ
      set k : ℕ := C.card
      have hk_le : k ≤ n - 1 := by
        calc
          k = C.card := rfl
          _ ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ C
          _ = n - 1 := Fintype.card_fin (n - 1)
      have hk_lt : k < n := by omega
      set L : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ j.val < k
      set R : Finset (Fin (n - 1)) := Lᶜ
      have hL_card : L.card = k := by
        let eL : Fin k ≃ L :=
          { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by
              simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
              exact i.isLt⟩
            invFun := fun j ↦ ⟨j.1.val, by
              have hj := j.2
              simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact hj⟩
            left_inv := fun _ ↦ Fin.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
        rw [← Fintype.card_coe, ← Fintype.card_congr eL, Fintype.card_fin]
      have hC_eq_L : C.card = L.card := hL_card.symm
      have hD_eq_R : D.card = R.card := by
        have h1 : C.card + D.card = n - 1 := by
          simpa only [C, Fintype.card_fin] using Finset.card_compl_add_card D
        have h2 : R.card + L.card = n - 1 := by
          simpa only [R, Fintype.card_fin] using Finset.card_compl_add_card L
        omega
      let eC : C ≃ L := Finset.equivOfCardEq hC_eq_L
      let eD : D ≃ R := Finset.equivOfCardEq hD_eq_R
      let gPerm : Equiv.Perm (Fin (n - 1)) :=
        { toFun := fun u ↦ if h : u ∈ C then (eC ⟨u, h⟩).1 else
            (eD ⟨u, by simpa only [C, Finset.mem_compl, not_not] using h⟩).1
          invFun := fun v ↦ if h : v ∈ L then (eC.symm ⟨v, h⟩).1 else
            (eD.symm ⟨v, by simpa only [R, Finset.mem_compl] using h⟩).1
          left_inv := fun u ↦ by
            by_cases hu : u ∈ C
            · simp only [hu, (eC ⟨u, hu⟩).2, ↓reduceDIte]
              exact congrArg Subtype.val (eC.symm_apply_apply ⟨u, hu⟩)
            · have huD : u ∈ D := by simpa only [C, Finset.mem_compl, not_not] using hu
              have hnotL : (eD ⟨u, huD⟩).1 ∉ L := by
                have hR := (eD ⟨u, huD⟩).2
                simpa only [R, Finset.mem_compl] using hR
              simp only [hu, hnotL, ↓reduceDIte]
              exact congrArg Subtype.val (eD.symm_apply_apply ⟨u, huD⟩)
          right_inv := fun v ↦ by
            by_cases hv : v ∈ L
            · simp only [hv, (eC.symm ⟨v, hv⟩).2, ↓reduceDIte]
              exact congrArg Subtype.val (eC.apply_symm_apply ⟨v, hv⟩)
            · have hvR : v ∈ R := by simpa only [R, Finset.mem_compl] using hv
              have hnotC : (eD.symm ⟨v, hvR⟩).1 ∉ C := by
                have hD := (eD.symm ⟨v, hvR⟩).2
                simpa only [C, Finset.mem_compl, not_not] using hD
              simp only [hv, hnotC, ↓reduceDIte]
              exact congrArg Subtype.val (eD.apply_symm_apply ⟨v, hvR⟩) }
      set I : Finset (Fin (n - 1)) := Finset.univ.filter fun v ↦ ∃ u, α.toFun u = some v
      have hα_dom_val : ∀ u : D, { v : I // α.toFun u.1 = some v.1 } := fun u ↦ by
        have hsome : (α.toFun u.1).isSome := (Finset.mem_filter.mp u.2).2
        have hget : α.toFun u.1 = some ((α.toFun u.1).get hsome) := (Option.some_get hsome).symm
        refine ⟨⟨(α.toFun u.1).get hsome, ?_⟩, hget⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u.1, hget⟩
      let eDI : D ≃ I :=
        Equiv.ofBijective (fun u ↦ (hα_dom_val u).1)
          ⟨fun u₁ u₂ h ↦ Subtype.ext (α.inj' (hα_dom_val u₁).2
              ((congrArg Subtype.val h) ▸ (hα_dom_val u₂).2)),
           fun v ↦ by
             obtain ⟨u, huv⟩ := (Finset.mem_filter.mp v.2).2
             have huD : u ∈ D := by
               simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, huv, Option.isSome_some]
             refine ⟨⟨u, huD⟩, Subtype.ext ?_⟩
             have hspec := (hα_dom_val ⟨u, huD⟩).2
             exact Option.some.inj (hspec.symm.trans huv)⟩
      have hR_eq_I : R.card = I.card := by
        rw [← hD_eq_R, ← Fintype.card_coe, ← Fintype.card_coe]
        exact Fintype.card_congr eDI
      have hL_eq_Ic : L.card = Iᶜ.card := by
        have h1 : R.card + L.card = n - 1 := by
          simpa only [R, Fintype.card_fin] using Finset.card_compl_add_card L
        have h2 : Iᶜ.card + I.card = n - 1 := by
          simpa only [Fintype.card_fin] using Finset.card_compl_add_card I
        omega
      let eRI : R ≃ I := eD.symm.trans eDI
      let eLIc : L ≃ ↥(Iᶜ) := Finset.equivOfCardEq hL_eq_Ic
      let hPerm : Equiv.Perm (Fin (n - 1)) :=
        { toFun := fun v ↦ if h : v ∈ R then (eRI ⟨v, h⟩).1 else
            (eLIc ⟨v, by simpa only [R, Finset.mem_compl, not_not] using h⟩).1
          invFun := fun w ↦ if h : w ∈ I then (eRI.symm ⟨w, h⟩).1 else
            (eLIc.symm ⟨w, by simpa only [Finset.mem_compl] using h⟩).1
          left_inv := fun v ↦ by
            by_cases hv : v ∈ R
            · simp only [hv, (eRI ⟨v, hv⟩).2, ↓reduceDIte]
              exact congrArg Subtype.val (eRI.symm_apply_apply ⟨v, hv⟩)
            · have hvL : v ∈ L := by simpa only [R, Finset.mem_compl, not_not] using hv
              have hnotI : (eLIc ⟨v, hvL⟩).1 ∉ I := by
                have hIc := (eLIc ⟨v, hvL⟩).2
                simpa only [Finset.mem_compl] using hIc
              simp only [hv, hnotI, ↓reduceDIte]
              exact congrArg Subtype.val (eLIc.symm_apply_apply ⟨v, hvL⟩)
          right_inv := fun w ↦ by
            by_cases hw : w ∈ I
            · simp only [hw, (eRI.symm ⟨w, hw⟩).2, ↓reduceDIte]
              exact congrArg Subtype.val (eRI.apply_symm_apply ⟨w, hw⟩)
            · have hwIc : w ∈ Iᶜ := by simpa only [Finset.mem_compl] using hw
              have hnotR : (eLIc.symm ⟨w, hwIc⟩).1 ∉ R := by
                have hL := (eLIc.symm ⟨w, hwIc⟩).2
                simpa only [R, Finset.mem_compl, not_not] using hL
              simp only [hw, hnotR, ↓reduceDIte]
              exact congrArg Subtype.val (eLIc.apply_symm_apply ⟨w, hwIc⟩) }
      let gT : Transform (Fin n) := liftPermToFin n hn gPerm
      let hT : Transform (Fin n) := liftPermToFin n hn hPerm
      have hg_mem : gT ∈ (rystsovAutomaton n hn).transitionMonoid :=
        Submonoid.closure_mono (Set.subset_insert _ _) (liftPermToFin_mem_closure hn gPerm)
      have hh_mem : hT ∈ (rystsovAutomaton n hn).transitionMonoid :=
        Submonoid.closure_mono (Set.subset_insert _ _) (liftPermToFin_mem_closure hn hPerm)
      let eT : Transform (Fin n) := gT * rystsovKillPrefix n hn k hk_lt * hT
      have he_mem : eT ∈ (rystsovAutomaton n hn).transitionMonoid :=
        Submonoid.mul_mem _ (Submonoid.mul_mem _ hg_mem (rystsovKillPrefix_mem hn k hk_lt)) hh_mem
      refine ⟨⟨eT, he_mem⟩, PartialBij.ext_toFun fun u ↦ ?_⟩
      change (if h : (eval eT ⟨u.val + 1, by omega⟩).val = 0 then none
        else some ⟨(eval eT ⟨u.val + 1, by omega⟩).val - 1, by omega⟩) = α.toFun u
      by_cases huC : u ∈ C
      · have hgu_L : gPerm u ∈ L := by
          change (if h : u ∈ C then (eC ⟨u, h⟩).1 else _) ∈ L
          simp only [huC, ↓reduceDIte]
          exact (eC ⟨u, huC⟩).2
        have hgu_lt : (gPerm u).val < k := (Finset.mem_filter.mp hgu_L).2
        have he_zero : eval eT ⟨u.val + 1, by omega⟩ = ⟨0, by omega⟩ := by
          rw [show eT = gT * rystsovKillPrefix n hn k hk_lt * hT from rfl,
            eval_mul, eval_mul, eval_liftPermToFin_succ hn gPerm u,
            eval_rystsovKillPrefix_of_le hn k hk_lt _ (by simp only; omega),
            eval_liftPermToFin_zero hn hPerm]
        have hval0 : (eval eT ⟨u.val + 1, by omega⟩).val = 0 := congrArg Fin.val he_zero
        simp only [hval0, ↓reduceDIte]
        have hu_notD : u ∉ D := by simpa only [C, Finset.mem_compl] using huC
        cases hαu : α.toFun u with
        | none => rfl
        | some v =>
          exfalso
          apply hu_notD
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, hαu, Option.isSome_some]
      · have huD : u ∈ D := by simpa only [C, Finset.mem_compl, not_not] using huC
        have hgu_eq : gPerm u = (eD ⟨u, huD⟩).1 := by
          change (if h : u ∈ C then (eC ⟨u, h⟩).1 else _) = _
          simp only [huC, ↓reduceDIte]
        have hgu_R : gPerm u ∈ R := hgu_eq ▸ (eD ⟨u, huD⟩).2
        have hgu_ge : k ≤ (gPerm u).val := by
          have hnotL : gPerm u ∉ L := by simpa only [R, Finset.mem_compl] using hgu_R
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotL
          exact hnotL
        have hhgu : hPerm (gPerm u) = (hα_dom_val ⟨u, huD⟩).1.1 := by
          change (if h : gPerm u ∈ R then (eRI ⟨gPerm u, h⟩).1 else _) = _
          simp only [hgu_R, ↓reduceDIte]
          have hsub : (⟨gPerm u, hgu_R⟩ : R) = eD ⟨u, huD⟩ := Subtype.ext hgu_eq
          rw [hsub]
          simp only [eRI, Equiv.trans_apply, Equiv.symm_apply_apply, eDI]
          rfl
        have he_val : eval eT ⟨u.val + 1, by omega⟩ =
            ⟨(hα_dom_val ⟨u, huD⟩).1.1.val + 1, by omega⟩ := by
          rw [show eT = gT * rystsovKillPrefix n hn k hk_lt * hT from rfl,
            eval_mul, eval_mul, eval_liftPermToFin_succ hn gPerm u,
            eval_rystsovKillPrefix_of_gt hn k hk_lt _ (by simp only; omega),
            eval_liftPermToFin_succ hn hPerm (gPerm u)]
          ext
          simp only [hhgu]
        have hne0 : (eval eT ⟨u.val + 1, by omega⟩).val ≠ 0 := by
          rw [he_val]
          simp only
          omega
        simp only [hne0, ↓reduceDIte, (hα_dom_val ⟨u, huD⟩).2]
        congr 1
        ext
        have hval := congrArg Fin.val he_val
        simp only at hval ⊢
        omega
  exact MulEquiv.ofBijective φ hbij

private theorem rystsovAutomaton_isSynchronizing {n : ℕ} (hn : 1 < n) :
    (rystsovAutomaton n hn).IsSynchronizing := by
  rw [MonoidalAutomaton.isSynchronizing_iff, isSynchronizing_iff]
  refine ⟨rystsovKillPrefix n hn (n - 1) (by omega), rystsovKillPrefix_mem hn (n - 1) (by omega),
    isConstant_iff.mpr ⟨⟨0, by omega⟩, fun s ↦ ?_⟩⟩
  exact eval_rystsovKillPrefix_of_le hn (n - 1) (by omega) s (by omega)

/-- Potential drop bound per generator of `R_n`: for any subset `A ⊆ Fin n \ {0}` and any
generator `x` of `R_n`, `∑ s ∈ (A.image (eval x)).erase 0, s.val + 1 ≥ ∑ s ∈ A, s.val`. -/
private theorem rystsov_potential_step {n : ℕ} (hn : 1 < n)
    {A : Finset (Fin n)} (h0 : (⟨0, by omega⟩ : Fin n) ∉ A)
    {x : Transform (Fin n)} (hx : x ∈ (rystsovAutomaton n hn).generators) :
    ∑ s ∈ A, s.val ≤ ∑ s ∈ (A.image (eval x)).erase ⟨0, by omega⟩, s.val + 1 := by
  classical
  rcases hx with rfl | ⟨i, rfl⟩
  · have hsub : A.erase ⟨1, hn⟩ ⊆ (A.image (eval (rystsovSingular n hn))).erase ⟨0, by omega⟩ := by
      intro s hs
      rw [Finset.mem_erase] at hs ⊢
      refine ⟨fun h ↦ h0 (h ▸ hs.2), Finset.mem_image.mpr ⟨s, hs.2, ?_⟩⟩
      simp only [rystsovSingular, eval_ofFun, hs.1, ↓reduceIte]
    have hle := Finset.sum_le_sum_of_subset (f := fun s : Fin n ↦ s.val) hsub
    by_cases h1 : (⟨1, hn⟩ : Fin n) ∈ A
    · have hsplit := (Finset.add_sum_erase A (fun s : Fin n ↦ s.val) h1).symm
      simp only at hsplit
      omega
    · rw [Finset.erase_eq_of_notMem h1] at hle
      omega
  · set a : Fin n := ⟨i.val + 1, by omega⟩
    set b : Fin n := ⟨i.val + 2, by omega⟩
    have hab : a ≠ b := by
      intro h
      have := congrArg Fin.val h
      simp only [a, b] at this
      omega
    have h0im : (⟨0, by omega⟩ : Fin n) ∉ A.image (eval (rystsovSwap n i)) := by
      intro hm
      obtain ⟨s, hsA, hs0⟩ := Finset.mem_image.mp hm
      have h0eq : eval (rystsovSwap n i) ⟨0, by omega⟩ = ⟨0, by omega⟩ := eval_rystsovSwap_zero i
      rw [rystsovSwap, eval_ofFun] at hs0 h0eq
      have : s = ⟨0, by omega⟩ := (Equiv.swap a b).injective (hs0.trans h0eq.symm)
      exact h0 (this ▸ hsA)
    rw [Finset.erase_eq_of_notMem h0im]
    have hinj : Set.InjOn (eval (rystsovSwap n i)) A := fun x _ y _ h ↦ by
      simp only [rystsovSwap, eval_ofFun] at h
      exact (Equiv.swap a b).injective h
    rw [Finset.sum_image hinj]
    by_cases ha : a ∈ A
    · by_cases hb : b ∈ A
      · have heq : ∑ x ∈ A, (eval (rystsovSwap n i) x).val = ∑ x ∈ A, x.val := by
          have hb' : b ∈ A.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
          rw [← Finset.add_sum_erase A (fun x : Fin n ↦ (eval (rystsovSwap n i) x).val) ha,
            ← Finset.add_sum_erase (A.erase a) (fun x : Fin n ↦ (eval (rystsovSwap n i) x).val) hb',
            ← Finset.add_sum_erase A (fun x : Fin n ↦ x.val) ha,
            ← Finset.add_sum_erase (A.erase a) (fun x : Fin n ↦ x.val) hb']
          have hfa : eval (rystsovSwap n i) a = b := by
            rw [rystsovSwap, eval_ofFun]; exact Equiv.swap_apply_left a b
          have hfb : eval (rystsovSwap n i) b = a := by
            rw [rystsovSwap, eval_ofFun]; exact Equiv.swap_apply_right a b
          have hrest : ∑ x ∈ (A.erase a).erase b, (eval (rystsovSwap n i) x).val =
              ∑ x ∈ (A.erase a).erase b, x.val := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hx
            rw [rystsovSwap, eval_ofFun, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]
          rw [hfa, hfb, hrest]
          omega
        omega
      · rw [← Finset.add_sum_erase A (fun x : Fin n ↦ (eval (rystsovSwap n i) x).val) ha,
          ← Finset.add_sum_erase A (fun x : Fin n ↦ x.val) ha]
        have hfa : eval (rystsovSwap n i) a = b := by
          rw [rystsovSwap, eval_ofFun]; exact Equiv.swap_apply_left a b
        have hrest : ∑ x ∈ A.erase a, (eval (rystsovSwap n i) x).val =
            ∑ x ∈ A.erase a, x.val := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_erase] at hx
          have hxb : x ≠ b := fun h ↦ hb (h ▸ hx.2)
          rw [rystsovSwap, eval_ofFun, Equiv.swap_apply_of_ne_of_ne hx.1 hxb]
        rw [hfa, hrest]
        simp only [a, b]
        omega
    · by_cases hb : b ∈ A
      · rw [← Finset.add_sum_erase A (fun x : Fin n ↦ (eval (rystsovSwap n i) x).val) hb,
          ← Finset.add_sum_erase A (fun x : Fin n ↦ x.val) hb]
        have hfb : eval (rystsovSwap n i) b = a := by
          rw [rystsovSwap, eval_ofFun]; exact Equiv.swap_apply_right a b
        have hrest : ∑ x ∈ A.erase b, (eval (rystsovSwap n i) x).val =
            ∑ x ∈ A.erase b, x.val := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_erase] at hx
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hx.2)
          rw [rystsovSwap, eval_ofFun, Equiv.swap_apply_of_ne_of_ne hxa hx.1]
        rw [hfb, hrest]
        simp only [a, b]
        omega
      · have heq : ∑ x ∈ A, (eval (rystsovSwap n i) x).val = ∑ x ∈ A, x.val := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
          have hxb : x ≠ b := fun h ↦ hb (h ▸ hx)
          rw [rystsovSwap, eval_ofFun, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        omega

/-- Lower bound (Rystsov [14], proved unconditionally here): `rt(R_n) ≥ n(n - 1) / 2`. -/
private theorem rystsovAutomaton_lower_bound {n : ℕ} (hn : 1 < n) :
    n * (n - 1) / 2 ≤ resetThreshold (rystsovAutomaton n hn) := by
  classical
  have hsync := rystsovAutomaton_isSynchronizing hn
  obtain ⟨c, hcM, hc_const, hclen⟩ := exists_constant_wordLength_eq_resetThreshold hsync
  obtain ⟨w, hwX, hwprod, hwlen⟩ := exists_list_of_mem_closure hcM
  have hstep_list : ∀ l : List (Transform (Fin n)),
      (∀ x ∈ l, x ∈ (rystsovAutomaton n hn).generators) →
      ∀ A : Finset (Fin n), (⟨0, by omega⟩ : Fin n) ∉ A →
        ∑ s ∈ A, s.val ≤
          ∑ s ∈ (A.image (eval l.prod)).erase ⟨0, by omega⟩, s.val + l.length := by
    intro l
    induction l with
    | nil =>
      intro _ A h0
      have him : A.image (eval (1 : Transform (Fin n))) = A := by
        ext s
        simp only [Finset.mem_image, eval_one, exists_eq_right]
      rw [List.prod_nil, him, Finset.erase_eq_of_notMem h0, List.length_nil, add_zero]
    | cons a t ih =>
      intro hl A h0
      have haX : a ∈ (rystsovAutomaton n hn).generators := hl a (List.mem_cons_self ..)
      have htX : ∀ x ∈ t, x ∈ (rystsovAutomaton n hn).generators :=
        fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
      have h1 := rystsov_potential_step hn h0 haX
      set A' := (A.image (eval a)).erase ⟨0, by omega⟩
      have h0' : (⟨0, by omega⟩ : Fin n) ∉ A' := Finset.notMem_erase _ _
      have h2 := ih htX A' h0'
      have hsub : (A'.image (eval t.prod)).erase ⟨0, by omega⟩ ⊆
          (A.image (eval (a :: t).prod)).erase ⟨0, by omega⟩ := by
        intro s hs
        rw [Finset.mem_erase, Finset.mem_image] at hs
        obtain ⟨hs0, y, hyA', hy_eq⟩ := hs
        have hyA : y ∈ A.image (eval a) := (Finset.mem_erase.mp hyA').2
        obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hyA
        rw [Finset.mem_erase]
        refine ⟨hs0, Finset.mem_image.mpr ⟨u, huA, ?_⟩⟩
        rw [List.prod_cons, eval_mul, hy_eq]
      have hsum_le := Finset.sum_le_sum_of_subset (f := fun s : Fin n ↦ s.val) hsub
      simp only [List.length_cons]
      omega
  set A₀ : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
  have h0A₀ : (⟨0, by omega⟩ : Fin n) ∉ A₀ := Finset.notMem_erase _ _
  have hsumA₀ : ∑ s ∈ A₀, s.val = n * (n - 1) / 2 := by
    have h0mem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hsplit : (⟨0, by omega⟩ : Fin n).val + ∑ s ∈ A₀, s.val = ∑ s : Fin n, s.val :=
      Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun s : Fin n ↦ s.val) h0mem
    have huniv : ∑ s : Fin n, s.val = n * (n - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n]
      exact Finset.sum_range_id n
    simp only [zero_add] at hsplit
    exact hsplit.trans huniv
  have hc_zero : ∀ s : Fin n, eval c s = ⟨0, by omega⟩ := by
    obtain ⟨z, hz⟩ := isConstant_iff.mp hc_const
    have hz0 : z = ⟨0, by omega⟩ := by
      rw [← hz ⟨0, by omega⟩]
      exact (eval_rystsov_zero_and_inj hn hcM).1
    intro s
    rw [hz s, hz0]
  have him_empty : (A₀.image (eval w.prod)).erase ⟨0, by omega⟩ = ∅ := by
    ext s
    simp only [Finset.mem_erase, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
    intro hs0 ⟨u, _, hu⟩
    rw [hwprod, hc_zero u] at hu
    exact hs0 hu.symm
  have hbound := hstep_list w hwX A₀ h0A₀
  rw [hsumA₀, him_empty, Finset.sum_empty, zero_add, hwlen, hclen] at hbound
  exact hbound

/-- Idempotents in the transition monoid of `R_n` commute (transferred from `I_{n-1}(U)`). -/
private theorem rystsovMonoid_commuting_idempotents {n : ℕ} (hn : 1 < n) :
    ∀ e₁ ∈ (rystsovAutomaton n hn).transitionMonoid,
      ∀ e₂ ∈ (rystsovAutomaton n hn).transitionMonoid,
        IsIdempotentElem e₁ → IsIdempotentElem e₂ → Commute e₁ e₂ := by
  intro e₁ he₁ e₂ he₂ hid₁ hid₂
  let φ := rystsovMonoidEquivPartialBij n hn
  have hid₁' : IsIdempotentElem (φ ⟨e₁, he₁⟩) := by
    change φ ⟨e₁, he₁⟩ * φ ⟨e₁, he₁⟩ = φ ⟨e₁, he₁⟩
    rw [← map_mul]
    exact congrArg φ (Subtype.ext hid₁)
  have hid₂' : IsIdempotentElem (φ ⟨e₂, he₂⟩) := by
    change φ ⟨e₂, he₂⟩ * φ ⟨e₂, he₂⟩ = φ ⟨e₂, he₂⟩
    rw [← map_mul]
    exact congrArg φ (Subtype.ext hid₂)
  have hcomm' := PartialBij.commute_of_isIdempotentElem hid₁' hid₂'
  have hsub : (⟨e₁, he₁⟩ : (rystsovAutomaton n hn).transitionMonoid) * ⟨e₂, he₂⟩ =
      ⟨e₂, he₂⟩ * ⟨e₁, he₁⟩ :=
    φ.injective (by rw [map_mul, map_mul]; exact hcomm')
  exact congrArg Subtype.val hsub

/-- Exact reset threshold of Rystsov's automaton `R_n` (Rystsov [14], Section 7):
`rt(R_n) = n(n - 1) / 2` for all `n > 1`. -/
theorem resetThreshold_rystsovAutomaton (n : ℕ) (hn : 1 < n) :
    resetThreshold (rystsovAutomaton n hn) = n * (n - 1) / 2 := by
  apply le_antisymm
  · have hle := resetThreshold_le_of_commuting_idempotents (rystsovAutomaton_isSynchronizing hn)
      (rystsovMonoid_commuting_idempotents hn)
    simpa only [Nat.card_fin] using hle
  · exact rystsovAutomaton_lower_bound hn

/-- Theorem 17 (transformation-monoid form): the transformation monoid `M ≅ I_{n-1}(U)` on
`Fin n` satisfies `rt(M) = n(n - 1) / 2` for all `n > 1`. -/
theorem monoidResetThreshold_rystsovMonoid (n : ℕ) (hn : 1 < n) :
    monoidResetThreshold (rystsovAutomaton n hn).transitionMonoid = n * (n - 1) / 2 := by
  apply le_antisymm
  · refine monoidResetThreshold_le fun X hX ↦ ?_
    have hsync : (MonoidalAutomaton.mk X).IsSynchronizing := by
      rw [MonoidalAutomaton.isSynchronizing_iff, MonoidalAutomaton.transitionMonoid_mk, hX]
      exact MonoidalAutomaton.isSynchronizing_iff.mp (rystsovAutomaton_isSynchronizing hn)
    have hcomm : ∀ e₁ ∈ (MonoidalAutomaton.mk X).transitionMonoid,
        ∀ e₂ ∈ (MonoidalAutomaton.mk X).transitionMonoid,
          IsIdempotentElem e₁ → IsIdempotentElem e₂ → Commute e₁ e₂ := by
      rw [MonoidalAutomaton.transitionMonoid_mk, hX]
      exact rystsovMonoid_commuting_idempotents hn
    have hle := resetThreshold_le_of_commuting_idempotents hsync hcomm
    simpa only [Nat.card_fin] using hle
  · rw [← resetThreshold_rystsovAutomaton n hn]
    exact resetThreshold_le_monoidResetThreshold
      (M := (rystsovAutomaton n hn).transitionMonoid)
      (X := (rystsovAutomaton n hn).generators) rfl

private theorem wordLength_subtype_eq {M : Type u} [Monoid M] {S : Submonoid M}
    {X : Set M} {X' : Set ↥S} (hX' : Subtype.val '' X' = X) {m : ↥S}
    (hm : m ∈ Submonoid.closure X') :
    wordLength X' m = wordLength X m.1 := by
  have hmX : m.1 ∈ Submonoid.closure X := by
    obtain ⟨w, hw, hprod⟩ := mem_closure_iff_exists_list.mp hm
    refine mem_closure_iff_exists_list.mpr ⟨w.map Subtype.val, ?_, ?_⟩
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [← hX']
      exact ⟨y, hw y hy, rfl⟩
    · rw [← Submonoid.coe_list_prod, hprod]
  apply le_antisymm
  · obtain ⟨w, hw, hprod, hlen⟩ := exists_list_of_mem_closure hmX
    have hw_mem : ∀ x ∈ w, ∃ y ∈ X', y.1 = x := fun x hx ↦ by
      have := hw x hx
      rw [← hX'] at this
      exact this
    let liftList : (l : List M) → (∀ x ∈ l, ∃ y ∈ X', y.1 = x) →
        { u : List ↥S // (∀ y ∈ u, y ∈ X') ∧ u.map Subtype.val = l } :=
      fun l ↦
        List.recOn l (fun _ ↦ ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩)
          (fun a t ih h ↦
            let ha := h a (List.mem_cons_self ..)
            let rest := ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
            ⟨ha.choose :: rest.1, fun y hy ↦ by
              rw [List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact ha.choose_spec.1
              · exact rest.2.1 y hy,
              by simp only [List.map_cons, ha.choose_spec.2, rest.2.2]⟩)
    obtain ⟨u, huX', humap⟩ := liftList w hw_mem
    have huprod : u.prod = m := by
      apply Subtype.ext
      rw [Submonoid.coe_list_prod, humap, hprod]
    calc
      wordLength X' m = wordLength X' u.prod := by rw [huprod]
      _ ≤ u.length := wordLength_le_length huX'
      _ = w.length := by rw [← List.length_map Subtype.val, humap]
      _ = wordLength X m.1 := hlen
  · obtain ⟨w, hw, hprod, hlen⟩ := exists_list_of_mem_closure hm
    have hmap : ∀ x ∈ w.map Subtype.val, x ∈ X := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [← hX']
      exact ⟨y, hw y hy, rfl⟩
    have hmprod : (w.map Subtype.val).prod = m.1 := by
      rw [← Submonoid.coe_list_prod, hprod]
    calc
      wordLength X m.1 = wordLength X (w.map Subtype.val).prod := by rw [hmprod]
      _ ≤ (w.map Subtype.val).length := wordLength_le_length hmap
      _ = w.length := List.length_map _
      _ = wordLength X' m := hlen

/-- Theorem 17 (symmetric inverse monoid form): for all `n > 1`, the reset threshold of the
symmetric inverse monoid `I_{n-1}(U)` (maximum generator length of the zero element over all
generating sets) equals `n(n - 1) / 2`. -/
theorem zeroResetThreshold_partialBij (n : ℕ) (hn : 1 < n) :
    zeroResetThreshold (PartialBij (Fin (n - 1))) = n * (n - 1) / 2 := by
  let M := (rystsovAutomaton n hn).transitionMonoid
  let φ : ↥M ≃* PartialBij (Fin (n - 1)) := rystsovMonoidEquivPartialBij n hn
  let c₀ : Transform (Fin n) := rystsovKillPrefix n hn (n - 1) (by omega)
  have hc₀M : c₀ ∈ M := rystsovKillPrefix_mem hn (n - 1) (by omega)
  have hc₀_val : ∀ s : Fin n, eval c₀ s = ⟨0, by omega⟩ :=
    fun s ↦ eval_rystsovKillPrefix_of_le hn (n - 1) (by omega) s (by omega)
  have hc₀_const : IsConstant c₀ := isConstant_iff.mpr ⟨⟨0, by omega⟩, hc₀_val⟩
  have hφ_c₀ : φ ⟨c₀, hc₀M⟩ = 0 := PartialBij.ext_toFun fun j ↦ by
    have h0 : (eval c₀ ⟨j.val + 1, by omega⟩).val = 0 := congrArg Fin.val (hc₀_val _)
    rw [PartialBij.zero_toFun]
    change (if h : (eval c₀ ⟨j.val + 1, by omega⟩).val = 0 then none else _) = none
    simp only [h0, ↓reduceDIte]
  have huniq_const : ∀ c ∈ M, IsConstant c → c = c₀ := by
    intro c hcM hc_const
    obtain ⟨z, hz⟩ := isConstant_iff.mp hc_const
    have hz0 : z = ⟨0, by omega⟩ := by
      rw [← hz ⟨0, by omega⟩]
      exact (eval_rystsov_zero_and_inj hn hcM).1
    exact transform_ext fun s ↦ by rw [hz s, hz0, hc₀_val s]
  have hlen_sub : ∀ X : Set (Transform (Fin n)), Submonoid.closure X = M →
      ∀ X' : Set ↥M, Subtype.val '' X' = X → Submonoid.closure X' = ⊤ →
        wordLength (φ '' X') 0 = resetThreshold ⟨X⟩ := by
    intro X hX X' hX' hX'top
    have hsub_len : wordLength (φ '' X') (φ ⟨c₀, hc₀M⟩) = wordLength X' ⟨c₀, hc₀M⟩ :=
      wordLength_map_mulEquiv φ X' ⟨c₀, hc₀M⟩
    rw [hφ_c₀] at hsub_len
    rw [hsub_len, wordLength_subtype_eq hX' (by rw [hX'top]; trivial)]
    have hrt_eq : resetThreshold ⟨X⟩ = wordLength X c₀ := by
      apply le_antisymm
      · exact resetThreshold_le (by rw [MonoidalAutomaton.transitionMonoid_mk, hX]; exact hc₀M)
          hc₀_const
      · have hsync : (MonoidalAutomaton.mk X).IsSynchronizing := by
          rw [MonoidalAutomaton.isSynchronizing_iff, MonoidalAutomaton.transitionMonoid_mk, hX]
          exact isSynchronizing_iff.mpr ⟨c₀, hc₀M, hc₀_const⟩
        obtain ⟨c, hcX, hcconst, hclen⟩ := exists_constant_wordLength_eq_resetThreshold hsync
        have hcM' : c ∈ M := by rw [← hX]; exact hcX
        rw [← hclen, huniq_const c hcM' hcconst]
    exact hrt_eq.symm
  rw [← monoidResetThreshold_rystsovMonoid n hn]
  apply le_antisymm
  · refine zeroResetThreshold_le fun Y hY ↦ ?_
    set X' : Set ↥M := φ.symm '' Y
    set X : Set (Transform (Fin n)) := Subtype.val '' X'
    have hX'_clos : Submonoid.closure X' = ⊤ := by
      ext m
      simp only [Submonoid.mem_top, iff_true]
      have hmY : φ m ∈ Submonoid.closure Y := by rw [hY]; trivial
      obtain ⟨w, hwY, hprod⟩ := mem_closure_iff_exists_list.mp hmY
      refine mem_closure_iff_exists_list.mpr ⟨w.map φ.symm, ?_, ?_⟩
      · intro x hx
        rw [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, hwY y hy, rfl⟩
      · rw [← map_list_prod φ.symm, hprod, MulEquiv.symm_apply_apply]
    have hX_clos : Submonoid.closure X = M := by
      apply le_antisymm
      · refine Submonoid.closure_le.mpr ?_
        rintro x ⟨y, _, rfl⟩
        exact y.2
      · intro x hxM
        have hm : (⟨x, hxM⟩ : ↥M) ∈ Submonoid.closure X' := by rw [hX'_clos]; trivial
        obtain ⟨w, hw, hprod⟩ := mem_closure_iff_exists_list.mp hm
        refine mem_closure_iff_exists_list.mpr ⟨w.map Subtype.val, ?_, ?_⟩
        · intro z hz
          rw [List.mem_map] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          exact ⟨y, hw y hy, rfl⟩
        · rw [← Submonoid.coe_list_prod, hprod]
    have hφX' : φ '' X' = Y := by
      ext y
      simp only [Set.mem_image, X']
      constructor
      · rintro ⟨_, ⟨z, hzY, rfl⟩, rfl⟩
        simpa only [MulEquiv.apply_symm_apply] using hzY
      · intro hyY
        exact ⟨φ.symm y, ⟨y, hyY, rfl⟩, MulEquiv.apply_symm_apply φ y⟩
    have heq := hlen_sub X hX_clos X' rfl hX'_clos
    rw [hφX'] at heq
    rw [heq]
    exact resetThreshold_le_monoidResetThreshold hX_clos
  · refine monoidResetThreshold_le fun X hX ↦ ?_
    have hX_mem : ∀ x ∈ X, x ∈ M := fun x hx ↦ by
      change x ∈ (rystsovAutomaton n hn).transitionMonoid
      rw [← hX]
      exact Submonoid.subset_closure hx
    set X' : Set ↥M := { y : ↥M | y.1 ∈ X }
    have hX'_img : Subtype.val '' X' = X := by
      ext x
      simp only [Set.mem_image, X', Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hxX
        exact ⟨⟨x, hX_mem x hxX⟩, hxX, rfl⟩
    have hX'_clos : Submonoid.closure X' = ⊤ := by
      ext y
      simp only [Submonoid.mem_top, iff_true]
      have hyX : y.1 ∈ Submonoid.closure X := by rw [hX]; exact y.2
      obtain ⟨w, hwX, hprod⟩ := mem_closure_iff_exists_list.mp hyX
      have hw_mem : ∀ x ∈ w, ∃ z ∈ X', z.1 = x := fun x hx ↦
        ⟨⟨x, hX_mem x (hwX x hx)⟩, hwX x hx, rfl⟩
      let liftList : (l : List (Transform (Fin n))) → (∀ x ∈ l, ∃ z ∈ X', z.1 = x) →
          { u : List ↥M // (∀ z ∈ u, z ∈ X') ∧ u.map Subtype.val = l } :=
        fun l ↦
          List.recOn l (fun _ ↦ ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩)
            (fun a t ih h ↦
              let ha := h a (List.mem_cons_self ..)
              let rest := ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
              ⟨ha.choose :: rest.1, fun z hz ↦ by
                rw [List.mem_cons] at hz
                rcases hz with rfl | hz
                · exact ha.choose_spec.1
                · exact rest.2.1 z hz,
                by simp only [List.map_cons, ha.choose_spec.2, rest.2.2]⟩)
      obtain ⟨u, huX', humap⟩ := liftList w hw_mem
      refine mem_closure_iff_exists_list.mpr ⟨u, huX', ?_⟩
      apply Subtype.ext
      rw [Submonoid.coe_list_prod, humap, hprod]
    have hY_clos : Submonoid.closure (φ '' X') = ⊤ := by
      ext α
      simp only [Submonoid.mem_top, iff_true]
      have hm : φ.symm α ∈ Submonoid.closure X' := by rw [hX'_clos]; trivial
      obtain ⟨w, hw, hprod⟩ := mem_closure_iff_exists_list.mp hm
      refine mem_closure_iff_exists_list.mpr ⟨w.map φ, ?_, ?_⟩
      · intro b hb
        rw [List.mem_map] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        exact ⟨a, hw a ha, rfl⟩
      · rw [← map_list_prod φ, hprod, MulEquiv.apply_symm_apply]
    have heq := hlen_sub X hX X' hX'_img hX'_clos
    rw [← heq]
    exact wordLength_zero_le_zeroResetThreshold hY_clos

end RystsovAutomatonAndTheorem17

end Papers.arxiv_2309_08321
