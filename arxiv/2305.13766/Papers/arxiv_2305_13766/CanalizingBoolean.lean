module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic

/-!
# Boolean Nested Canalization and Partial Nested Canalization

Defines canalization on Boolean subdomains (`IsCanalizingOnAt`, `IsCanalizingOn`), partial nested
canalization (`IsPartialNestedCanalizingWith`, `IsPartialNestedCanalizing`,
`IsPartialNestedCanalizingNet`), inductive partial peeling (`IsPartialNCPeel`, `pinEmbed`,
`pinSet`), and full-cube modified vs. strict nested canalization (`IsNestedCanalizing`,
`IsStrictNestedCanalizing`).
-/

@[expose] public section

namespace BooleanFunction

/-! ### Coordinate Pinning on Boolean Subdomains -/

/-- Embed a Boolean vector on `{j : ι // j ≠ i}` into `ι → Bool` by pinning coordinate `i` to `c`.
-/
def pinEmbed {ι : Type*} [DecidableEq ι] (i : ι) (c : Bool)
    (y : {j : ι // j ≠ i} → Bool) : ι → Bool :=
  fun j ↦ if h : j = i then c else y ⟨j, h⟩

/-- Value of `pinEmbed` at the pinned coordinate `i`. -/
@[simp]
lemma pinEmbed_self {ι : Type*} [DecidableEq ι] (i : ι) (c : Bool)
    (y : {j : ι // j ≠ i} → Bool) :
    pinEmbed i c y i = c := by
  simp [pinEmbed]

/-- Value of `pinEmbed` at any coordinate `j ≠ i`. -/
lemma pinEmbed_ne {ι : Type*} [DecidableEq ι] {i : ι} (c : Bool)
    (y : {j : ι // j ≠ i} → Bool) {j : ι} (h : j ≠ i) :
    pinEmbed i c y j = y ⟨j, h⟩ := by
  simp [pinEmbed, h]

/-- Pullback of a Boolean subdomain `X ⊆ (ι → Bool)` under pinning coordinate `i` to `c`. -/
def pinSet {ι : Type*} [DecidableEq ι] (X : Set (ι → Bool)) (i : ι) (c : Bool) :
    Set ({j : ι // j ≠ i} → Bool) :=
  {y | pinEmbed i c y ∈ X}

/-! ### Canalization and Partial Nested Canalization -/

/-- `f : X → Bool` is canalizing at coordinate `i` with input `a` and output `b`. -/
def IsCanalizingOnAt {ι : Type*} (X : Set (ι → Bool)) (f : X → Bool)
    (i : ι) (a b : Bool) : Prop :=
  ∀ x : X, x.1 i = a → f x = b

/-- Definitional characterization of `IsCanalizingOnAt`. -/
lemma isCanalizingOnAt_iff {ι : Type*} {X : Set (ι → Bool)} {f : X → Bool}
    {i : ι} {a b : Bool} :
    IsCanalizingOnAt X f i a b ↔ ∀ x : X, x.1 i = a → f x = b := Iff.rfl

/-- `f : X → Bool` is canalizing on `X` at some coordinate `i`. -/
def IsCanalizingOn {ι : Type*} (X : Set (ι → Bool)) (f : X → Bool) : Prop :=
  ∃ i a b, IsCanalizingOnAt X f i a b

/-- Existential characterization of `IsCanalizingOn`. -/
lemma isCanalizingOn_iff {ι : Type*} {X : Set (ι → Bool)} {f : X → Bool} :
    IsCanalizingOn X f ↔ ∃ i a b, IsCanalizingOnAt X f i a b := Iff.rfl

/-- Partial nested canalization witness `(σ, a, b)` for `f : X → Bool`. -/
def IsPartialNestedCanalizingWith {ι : Type*} [Fintype ι] (X : Set (ι → Bool)) (f : X → Bool)
    (σ : Fin (Fintype.card ι) ≃ ι) (a b : Fin (Fintype.card ι) → Bool) : Prop :=
  ∀ (r : Fin (Fintype.card ι)) (y : X),
    (∀ j : Fin (Fintype.card ι), j < r → y.1 (σ j) ≠ a j) →
    y.1 (σ r) = a r → f y = b r

/-- Definitional characterization of `IsPartialNestedCanalizingWith`. -/
lemma isPartialNestedCanalizingWith_iff {ι : Type*} [Fintype ι] {X : Set (ι → Bool)}
    {f : X → Bool} {σ : Fin (Fintype.card ι) ≃ ι} {a b : Fin (Fintype.card ι) → Bool} :
    IsPartialNestedCanalizingWith X f σ a b ↔
      ∀ (r : Fin (Fintype.card ι)) (y : X),
        (∀ j : Fin (Fintype.card ι), j < r → y.1 (σ j) ≠ a j) →
        y.1 (σ r) = a r → f y = b r := Iff.rfl

/-- `f : X → Bool` is partial nested canalizing on `X`. -/
def IsPartialNestedCanalizing {ι : Type*} [Fintype ι] (X : Set (ι → Bool))
    (f : X → Bool) : Prop :=
  ∃ σ a b, IsPartialNestedCanalizingWith X f σ a b

/-- Existential characterization of `IsPartialNestedCanalizing`. -/
lemma isPartialNestedCanalizing_iff {ι : Type*} [Fintype ι] {X : Set (ι → Bool)}
    {f : X → Bool} :
    IsPartialNestedCanalizing X f ↔ ∃ σ a b, IsPartialNestedCanalizingWith X f σ a b := Iff.rfl

/-- On a nonempty coordinate type `ι`, any partial nested canalizing function is canalizing. -/
lemma IsPartialNestedCanalizing.isCanalizingOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : Set (ι → Bool)} {f : X → Bool} (hf : IsPartialNestedCanalizing X f) :
    IsCanalizingOn X f := by
  obtain ⟨σ, a, b, h⟩ := hf
  let r0 : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  exact ⟨σ r0, a r0, b r0, fun y hy ↦ h r0 y (fun j hj ↦ False.elim (Fin.not_lt_zero j hj)) hy⟩

/-- Transport of `IsPartialNestedCanalizing` along an index equivalence `e : ι ≃ κ`. -/
lemma IsPartialNestedCanalizing.congr_index {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Set (ι → Bool)} {f : X → Bool} (hf : IsPartialNestedCanalizing X f) (e : ι ≃ κ) :
    IsPartialNestedCanalizing {y : κ → Bool | y ∘ e ∈ X} (fun y ↦ f ⟨y.1 ∘ e, y.2⟩) := by
  obtain ⟨σ, a, b, h⟩ := hf
  have hcard : Fintype.card κ = Fintype.card ι := (Fintype.card_congr e).symm
  let c : Fin (Fintype.card κ) ≃ Fin (Fintype.card ι) := finCongr hcard
  refine ⟨(c.trans σ).trans e, a ∘ c, b ∘ c, fun r y hprev hcur ↦ ?_⟩
  let x : X := ⟨y.1 ∘ e, y.2⟩
  refine h (c r) x (fun j hj ↦ ?_) ?_
  · have hlt : c.symm j < r := by
      rw [Fin.lt_def] at hj ⊢
      simpa [c] using hj
    simpa [x, c] using hprev (c.symm j) hlt
  · simpa [x] using hcur

/-- Equivalence of `IsPartialNestedCanalizing` under an index equivalence `e : ι ≃ κ`. -/
lemma isPartialNestedCanalizing_congr_index_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Set (ι → Bool)) (f : X → Bool) (e : ι ≃ κ) :
    IsPartialNestedCanalizing {y : κ → Bool | y ∘ e ∈ X} (fun y ↦ f ⟨y.1 ∘ e, y.2⟩) ↔
      IsPartialNestedCanalizing X f := by
  constructor
  · intro hf
    obtain ⟨σ, a, b, h⟩ := hf
    have hcard : Fintype.card ι = Fintype.card κ := Fintype.card_congr e
    let c : Fin (Fintype.card ι) ≃ Fin (Fintype.card κ) := finCongr hcard
    refine ⟨(c.trans σ).trans e.symm, a ∘ c, b ∘ c, fun r x hprev hcur ↦ ?_⟩
    have hy_mem : (x.1 ∘ e.symm) ∘ e ∈ X := by
      have : (x.1 ∘ e.symm) ∘ e = x.1 := by
        funext i
        simp
      rw [this]
      exact x.2
    let y : {y : κ → Bool | y ∘ e ∈ X} := ⟨x.1 ∘ e.symm, hy_mem⟩
    have hyx : (⟨y.1 ∘ e, y.2⟩ : X) = x := by
      ext i
      simp [y]
    rw [← hyx]
    refine h (c r) y (fun j hj ↦ ?_) ?_
    · have hlt : c.symm j < r := by
        rw [Fin.lt_def] at hj ⊢
        simpa [c] using hj
      simpa [y, c] using hprev (c.symm j) hlt
    · simpa [y] using hcur
  · exact fun hf ↦ hf.congr_index e

/-- A partial Boolean network `F : X → X` is partial nested canalizing if each coordinate function
is partial nested canalizing on `X`. -/
def IsPartialNestedCanalizingNet {ι : Type*} [Fintype ι] (X : Set (ι → Bool))
    (F : X → X) : Prop :=
  ∀ i : ι, IsPartialNestedCanalizing X (fun y ↦ (F y).1 i)

/-- Definitional characterization of `IsPartialNestedCanalizingNet`. -/
lemma isPartialNestedCanalizingNet_iff {ι : Type*} [Fintype ι] {X : Set (ι → Bool)}
    {F : X → X} :
    IsPartialNestedCanalizingNet X F ↔
      ∀ i : ι, IsPartialNestedCanalizing X (fun y ↦ (F y).1 i) := Iff.rfl

/-! ### Inductive Partial Peeling -/

/-- Inductive peeling characterization of partial nested canalization on a Boolean subdomain. -/
inductive IsPartialNCPeel.{u} :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (X : Set (ι → Bool)), (X → Bool) → Prop
  | empty {ι : Type u} [Fintype ι] [DecidableEq ι] (h : IsEmpty ι)
      (X : Set (ι → Bool)) (f : X → Bool) :
      IsPartialNCPeel X f
  | step {ι : Type u} [Fintype ι] [DecidableEq ι] {X : Set (ι → Bool)} (f : X → Bool)
      (i : ι) (a b : Bool) (hcan : IsCanalizingOnAt X f i a b)
      (hrest : IsPartialNCPeel (pinSet X i (!a)) (fun y ↦ f ⟨pinEmbed i (!a) y, y.2⟩)) :
      IsPartialNCPeel X f

private lemma isPartialNCPeel_of_pnc :
    ∀ (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Set (ι → Bool)) (f : X → Bool),
      Fintype.card ι = m → IsPartialNestedCanalizing X f → IsPartialNCPeel X f
  | 0, ι, _, _, X, f, hm, _ =>
      .empty (Fintype.card_eq_zero_iff.mp hm) X f
  | m + 1, ι, _, _, X, f, hm, hf => by
      obtain ⟨σ, a, b, h⟩ := hf
      let r0 : Fin (Fintype.card ι) := ⟨0, by omega⟩
      have hcan : IsCanalizingOnAt X f (σ r0) (a r0) (b r0) := fun x hx ↦
        h r0 x (fun j hj ↦ False.elim (Nat.not_lt_zero j.1 hj)) hx
      refine .step f (σ r0) (a r0) (b r0) hcan ?_
      have hcard_sub : Fintype.card {j : ι // j ≠ σ r0} = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hm]
        omega
      refine isPartialNCPeel_of_pnc m (pinSet X (σ r0) (!(a r0)))
        (fun y ↦ f ⟨pinEmbed (σ r0) (!(a r0)) y, y.2⟩) hcard_sub ?_
      let e0 : Fin (Fintype.card {j : ι // j ≠ σ r0}) ≃ Fin m := finCongr hcard_sub
      let e1 : Fin (m + 1) ≃ Fin (Fintype.card ι) := finCongr hm.symm
      have hsucc_ne : ∀ t : Fin m, σ (e1 t.succ) ≠ σ r0 := fun t heq ↦ by
        have h1 : e1 t.succ = r0 := σ.injective heq
        have hval := congrArg Fin.val h1
        dsimp [e1, r0] at hval
        omega
      let toSub : Fin (Fintype.card {j : ι // j ≠ σ r0}) → {j : ι // j ≠ σ r0} :=
        fun q ↦ ⟨σ (e1 (e0 q).succ), hsucc_ne (e0 q)⟩
      have htoSub_inj : Function.Injective toSub := fun q₁ q₂ heq ↦ by
        have h1 : σ (e1 (e0 q₁).succ) = σ (e1 (e0 q₂).succ) := congrArg Subtype.val heq
        have h2 : (e0 q₁).succ = (e0 q₂).succ := e1.injective (σ.injective h1)
        exact e0.injective (Fin.succ_injective _ h2)
      let σ' : Fin (Fintype.card {j : ι // j ≠ σ r0}) ≃ {j : ι // j ≠ σ r0} :=
        Equiv.ofBijective toSub ((Fintype.bijective_iff_injective_and_card toSub).mpr
          ⟨htoSub_inj, by simp⟩)
      refine ⟨σ', fun q ↦ a (e1 (e0 q).succ), fun q ↦ b (e1 (e0 q).succ), fun q y hprev hcur ↦ ?_⟩
      refine h (e1 (e0 q).succ) ⟨pinEmbed (σ r0) (!(a r0)) y.1, y.2⟩ (fun j hj ↦ ?_) ?_
      · by_cases hj0 : j = r0
        · subst hj0
          simp [pinEmbed_self]
        · have hj_pos : 0 < (e1.symm j).1 := by
            by_contra h0
            apply hj0
            have hval : (e1.symm j).1 = 0 := by omega
            have heq : e1.symm j = ⟨0, by omega⟩ := Fin.ext hval
            have := congrArg e1 heq
            rw [e1.apply_symm_apply] at this
            exact this.trans (Fin.ext rfl)
          let t : Fin m := ⟨(e1.symm j).1 - 1, by have := (e1.symm j).2; omega⟩
          have ht_succ : e1 t.succ = j := by
            have h1 : t.succ = e1.symm j := Fin.ext (by dsimp [t]; omega)
            rw [h1, e1.apply_symm_apply]
          have hlt : e0.symm t < q := by
            rw [Fin.lt_def] at hj ⊢
            have : t.1 < (e0 q).1 := by
              have hval : (e1 (e0 q).succ).1 = (e0 q).1 + 1 := rfl
              have hjval : j.1 = t.1 + 1 := by
                rw [← ht_succ]; rfl
              omega
            simpa [e0] using this
          have hp := hprev (e0.symm t) hlt
          have hne : σ j ≠ σ r0 := fun heq ↦ hj0 (σ.injective heq)
          have hpin : pinEmbed (σ r0) (!(a r0)) y.1 (σ j) = y.1 ⟨σ j, hne⟩ :=
            pinEmbed_ne (!(a r0)) y.1 hne
          dsimp only
          rw [hpin]
          have hσ_eq : σ' (e0.symm t) = ⟨σ j, hne⟩ := by
            ext
            simp [σ', toSub, ht_succ]
          rw [← hσ_eq]
          simpa [ht_succ] using hp
      · have hpin : pinEmbed (σ r0) (!(a r0)) y.1 (σ (e1 (e0 q).succ)) =
            y.1 ⟨σ (e1 (e0 q).succ), hsucc_ne (e0 q)⟩ :=
          pinEmbed_ne (!(a r0)) y.1 (hsucc_ne (e0 q))
        dsimp only
        rw [hpin]
        exact hcur

private lemma pnc_of_isPartialNCPeel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (ι → Bool)} {f : X → Bool} (hp : IsPartialNCPeel X f) :
    IsPartialNestedCanalizing X f := by
  induction hp with
  | @empty ι _ _ h X f =>
      have hcard : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr h
      let σ : Fin (Fintype.card ι) ≃ ι :=
        (finCongr hcard).trans (Equiv.equivOfIsEmpty (Fin 0) ι)
      exact ⟨σ, fun r ↦ False.elim (h.false (σ r)), fun r ↦ False.elim (h.false (σ r)),
        fun r ↦ False.elim (h.false (σ r))⟩
  | @step ι _ _ X f i a b hcan _ ih =>
      obtain ⟨σ', a', b', h'⟩ := ih
      have hcard : Fintype.card ι = Fintype.card {j : ι // j ≠ i} + 1 := by
        have hsub : Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
        omega
      let e : Fin (Fintype.card ι) ≃ Fin (Fintype.card {j : ι // j ≠ i} + 1) := finCongr hcard
      let toI : Fin (Fintype.card ι) → ι := fun r ↦
        Fin.cases i (fun t ↦ (σ' t).1) (e r)
      have htoI_inj : Function.Injective toI := fun r₁ r₂ heq ↦ by
        apply e.injective
        dsimp only [toI] at heq
        generalize e r₁ = s₁ at heq
        generalize e r₂ = s₂ at heq
        refine Fin.cases ?_ (fun t₁ ↦ ?_) s₁ heq
        · refine Fin.cases (fun _ ↦ rfl) (fun t₂ h ↦ False.elim ((σ' t₂).2 h.symm)) s₂
        · refine Fin.cases (fun h ↦ False.elim ((σ' t₁).2 h)) (fun t₂ h ↦ ?_) s₂
          exact congrArg Fin.succ (σ'.injective (Subtype.ext h))
      let σ : Fin (Fintype.card ι) ≃ ι :=
        Equiv.ofBijective toI ((Fintype.bijective_iff_injective_and_card toI).mpr
          ⟨htoI_inj, by simp⟩)
      let a₀ : Fin (Fintype.card ι) → Bool := fun r ↦ Fin.cases a a' (e r)
      let b₀ : Fin (Fintype.card ι) → Bool := fun r ↦ Fin.cases b b' (e r)
      refine ⟨σ, a₀, b₀, fun r y hprev hcur ↦ ?_⟩
      obtain ⟨s, hs⟩ : ∃ s, s = e r := ⟨e r, rfl⟩
      have hr : r = e.symm s := by rw [hs, e.symm_apply_apply]
      subst hr
      cases s using Fin.cases with
      | zero =>
        have hcur' : y.1 i = a := by simpa [σ, toI, a₀] using hcur
        simpa [b₀] using hcan y hcur'
      | succ t =>
        have h0_lt : e.symm 0 < e.symm t.succ := by
          rw [Fin.lt_def]
          simp [e]
        have hyi_ne : y.1 i ≠ a := by
          simpa [σ, toI, a₀] using hprev (e.symm 0) h0_lt
        have hyi_eq : y.1 i = !a := by
          cases hval : y.1 i <;> cases ha : a <;> simp [hval, ha] at hyi_ne ⊢
        let y' : {j : ι // j ≠ i} → Bool := fun j ↦ y.1 j.1
        have hpin_eq : pinEmbed i (!a) y' = y.1 := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [pinEmbed_self, hyi_eq]
          · simp [pinEmbed_ne, hji, y']
        have hy'_mem : y' ∈ pinSet X i (!a) := by
          change pinEmbed i (!a) y' ∈ X
          rw [hpin_eq]
          exact y.2
        have hfy : f ⟨pinEmbed i (!a) y', hy'_mem⟩ = f y := by
          congr 1
          exact Subtype.ext hpin_eq
        rw [← hfy]
        simpa [b₀] using h' t ⟨y', hy'_mem⟩
          (fun j hj ↦ by
            have hlt : e.symm j.succ < e.symm t.succ := by
              rw [Fin.lt_def]
              simpa [e] using Fin.succ_lt_succ_iff.mpr hj
            simpa [σ, toI, a₀, y'] using hprev (e.symm j.succ) hlt)
          (by simpa [σ, toI, a₀, y'] using hcur)

/-- Equivalence between `IsPartialNestedCanalizing` and inductive peeling `IsPartialNCPeel`. -/
lemma isPartialNestedCanalizing_iff_peel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Set (ι → Bool)) (f : X → Bool) :
    IsPartialNestedCanalizing X f ↔ IsPartialNCPeel X f :=
  ⟨isPartialNCPeel_of_pnc (Fintype.card ι) X f rfl, pnc_of_isPartialNCPeel⟩

/-! ### Full-Cube Modified and Strict Boolean Nested Canalization -/

/-- Modified Boolean nested canalization on the full hypercube `ι → Bool` (no complementary-output
requirement on the final uncanalized state). -/
def IsNestedCanalizing {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : Prop :=
  ∃ (σ : Fin (Fintype.card ι) ≃ ι) (a b : Fin (Fintype.card ι) → Bool),
    ∀ (r : Fin (Fintype.card ι)) (y : ι → Bool),
      (∀ j : Fin (Fintype.card ι), j < r → y (σ j) ≠ a j) →
      y (σ r) = a r → f y = b r

/-- Strict Boolean nested canalization on the full hypercube `ι → Bool` (requiring the uncanalized
default output to differ from the last canalized output when `ι` is nonempty). -/
def IsStrictNestedCanalizing {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : Prop :=
  ∃ (σ : Fin (Fintype.card ι) ≃ ι) (a b : Fin (Fintype.card ι) → Bool),
    (∀ (r : Fin (Fintype.card ι)) (y : ι → Bool),
      (∀ j : Fin (Fintype.card ι), j < r → y (σ j) ≠ a j) →
      y (σ r) = a r → f y = b r) ∧
    ∀ (h : 0 < Fintype.card ι) (y : ι → Bool),
      (∀ j : Fin (Fintype.card ι), y (σ j) ≠ a j) →
      f y = !(b ⟨Fintype.card ι - 1, by omega⟩)

/-- Every constant Boolean function is modified nested canalizing. -/
lemma isNestedCanalizing_const {ι : Type*} [Fintype ι] (c : Bool) :
    IsNestedCanalizing (fun _ : ι → Bool ↦ c) :=
  ⟨(Fintype.equivFin ι).symm, fun _ ↦ false, fun _ ↦ c, fun _ _ _ _ ↦ rfl⟩

/-- Restricting a modified nested canalizing Boolean function to any subdomain `X` yields a
partial nested canalizing function. -/
lemma IsNestedCanalizing.partial_of_subset {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool}
    (hf : IsNestedCanalizing f) (X : Set (ι → Bool)) :
    IsPartialNestedCanalizing X (fun y ↦ f y.1) := by
  obtain ⟨σ, a, b, h⟩ := hf
  exact ⟨σ, a, b, fun r y hprev hcur ↦ h r y.1 hprev hcur⟩

/-- No constant Boolean function on a nonempty coordinate set is strict nested canalizing. -/
lemma not_isStrictNestedCanalizing_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : Bool) :
    ¬ IsStrictNestedCanalizing (fun _ : ι → Bool ↦ c) := by
  rintro ⟨σ, a, b, hcan, hlast⟩
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  let rLast : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
  let y₀ : ι → Bool := fun i ↦ !(a (σ.symm i))
  have h1 : c = !(b rLast) := hlast hpos y₀ fun j ↦ by
    simp [y₀]
  let y₁ : ι → Bool := fun i ↦ if σ.symm i = rLast then a rLast else !(a (σ.symm i))
  have h2 : c = b rLast := hcan rLast y₁ (fun j hj ↦ by
    have hne : j ≠ rLast := hj.ne
    simp [y₁, hne]) (by simp [y₁])
  rw [h2] at h1
  exact Bool.not_ne_self (b rLast) h1.symm

end BooleanFunction
