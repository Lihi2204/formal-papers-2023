module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik D. Demaine, Yael Kirkpatrick, Rebecca
   Lin, "Graph Threading", arXiv:2309.10122, https://arxiv.org/abs/2309.10122, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.38. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10122.JunctionGraph
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Graph Threading: Obtaining a Closed Walk from Junction Graphs

Formalization of Section 2.2 and Theorem 2.2 of *Graph Threading* (Demaine, Kirkpatrick, and Lin,
`arXiv:2309.10122`):

- Given connected loopless junction multigraphs `J(v)` realizing a local threading `x` at every
  vertex `v`, their disjoint union over tubes forms the **threading multigraph** whose half-edges
  carry a fixed-point-free junction involution `α` and a tube-side-swapping involution `β`.
- Merging orbits of `⟨α, β⟩` via single-swap conjugations of `β` yields a transitive alternating
  Eulerian circuit using every junction-graph edge and every tube traversal once without U-turns.
- **Theorem 2.2** (`exists_graphThreading_of_isLocalThreading`,
  `exists_graphThreading_iff_isLocalThreading`): every local threading of a connected graph with
  minimum degree at least `2` lifts to a global graph threading with identical edge counts,
  unweighted length, and weighted length.
- **Optimality equivalences** (`isOptimalThreading_iff_isOptimalLocalThreading`,
  `isWeightedOptimalThreading_iff_isWeightedOptimalLocalThreading`).
-/

public section

namespace Papers.arxiv_2309_10122

section AlternatingEulerian

private lemma iterate_comp_ne_right {H : Type*} (α β : Equiv.Perm H)
    (hα : ∀ h, α (α h) = h) (hβ : ∀ h, β (β h) = h)
    (hα_ne : ∀ h, α h ≠ h) (hβ_ne : ∀ h, β h ≠ h) :
    ∀ (m : ℕ) (h : H), (α ∘ β)^[m] h ≠ β h := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro h
    cases m with
    | zero =>
      simpa using (hβ_ne h).symm
    | succ m' =>
      cases m' with
      | zero =>
        simpa [Function.comp] using hα_ne (β h)
      | succ k =>
        intro heq
        have hstep : (α ∘ β)^[k + 1] h = β ((α ∘ β) h) := by
          have h1 : α (β ((α ∘ β)^[k + 1] h)) = β h := by
            simpa [Function.iterate_succ_apply'] using heq
          have h2 : β ((α ∘ β)^[k + 1] h) = α (β h) := by
            have := congrArg α h1
            rwa [hα] at this
          have h3 := congrArg β h2
          rwa [hβ] at h3
        have hstep' : (α ∘ β)^[k] ((α ∘ β) h) = β ((α ∘ β) h) := by
          simpa [Function.iterate_succ_apply] using hstep
        exact ih k (by omega) ((α ∘ β) h) hstep'

private lemma exists_pos_period {H : Type*} [Finite H]
    (α β : Equiv.Perm H) (h₀ : H) :
    ∃ n : ℕ, 0 < n ∧ (α ∘ β)^[n] h₀ = h₀ := by
  have := Fintype.ofFinite H
  let f : Equiv.Perm H := β.trans α
  have hf_iter : ∀ n h, (f ^ n) h = (α ∘ β)^[n] h := by
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih =>
      intro h
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
      rfl
  have hfin : ∃ i j : Fin (Fintype.card H + 1), i ≠ j ∧
      (α ∘ β)^[i.val] h₀ = (α ∘ β)^[j.val] h₀ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card H + 1) ↦ (α ∘ β)^[i.val] h₀) (by simp)
  rcases hfin with ⟨i, j, hij, heq⟩
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i (Ne.symm hij) heq.symm hne.symm (by omega)
  refine ⟨j.val - i.val, by omega, ?_⟩
  rw [← hf_iter]
  have h1 : (f ^ i.val) ((f ^ (j.val - i.val)) h₀) = (f ^ i.val) h₀ := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega), hf_iter, hf_iter]
    exact heq.symm
  exact (f ^ i.val).injective h1

private lemma nextIdx_cast_val {m n : ℕ} (h : m = n) (i : Fin m) :
    (nextIdx i).val = (nextIdx (Fin.cast h i)).val := by
  subst h; rfl

private lemma nextIdx_nextIdx_cast_val {m n : ℕ} (h : m = n) (i : Fin m) :
    (nextIdx (nextIdx i)).val = (nextIdx (nextIdx (Fin.cast h i))).val := by
  subst h; rfl

private lemma orbit_period_and_partition {H : Type*} [Fintype H]
    (α β : Equiv.Perm H)
    (hα : ∀ h, α (α h) = h) (hβ : ∀ h, β (β h) = h)
    (hα_ne : ∀ h, α h ≠ h) (hβ_ne : ∀ h, β h ≠ h)
    (htrans : ∀ h₁ h₂ : H,
      Relation.EqvGen (fun x y : H ↦ y = α x ∨ y = β x) h₁ h₂)
    (h₀ : H) :
    ∃ p : ℕ, 0 < p ∧ 2 * p = Fintype.card H ∧
      (α ∘ β)^[p] h₀ = h₀ ∧
      (∀ i j : Fin p, (α ∘ β)^[i.val] h₀ = (α ∘ β)^[j.val] h₀ → i = j) ∧
      (∀ h : H, (∃ i : Fin p, h = (α ∘ β)^[i.val] h₀) ∨
        (∃ i : Fin p, h = β ((α ∘ β)^[i.val] h₀))) := by
  classical
  let f : Equiv.Perm H := β.trans α
  have hf_iter : ∀ n h, (f ^ n) h = (α ∘ β)^[n] h := by
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih =>
      intro h
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
      rfl
  have hpos_ex := exists_pos_period α β h₀
  let p := Nat.find hpos_ex
  have hp_spec : 0 < p ∧ (α ∘ β)^[p] h₀ = h₀ := Nat.find_spec hpos_ex
  have hp_min : ∀ n, 0 < n → n < p → (α ∘ β)^[n] h₀ ≠ h₀ :=
    fun n hn hlt heq ↦ Nat.find_min hpos_ex hlt ⟨hn, heq⟩
  have hinj : ∀ i j : Fin p, (α ∘ β)^[i.val] h₀ = (α ∘ β)^[j.val] h₀ → i = j := by
    intro i j heq
    by_contra hij
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i heq.symm (Ne.symm hij) hne.symm (by omega)
    have hdiff : (α ∘ β)^[j.val - i.val] h₀ = h₀ := by
      rw [← hf_iter]
      have h1 : (f ^ i.val) ((f ^ (j.val - i.val)) h₀) = (f ^ i.val) h₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega), hf_iter, hf_iter]
        exact heq.symm
      exact (f ^ i.val).injective h1
    exact hp_min (j.val - i.val) (by omega) (by have := j.isLt; omega) hdiff
  have hmod : ∀ n : ℕ, (α ∘ β)^[n] h₀ = (α ∘ β)^[n % p] h₀ := by
    intro n
    have hdiv : ∀ q r : ℕ, (α ∘ β)^[p * q + r] h₀ = (α ∘ β)^[r] h₀ := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have hEq : p * (q + 1) + r = (p * q + r) + p := by
          rw [Nat.mul_succ]; omega
        rw [hEq, Function.iterate_add_apply, hp_spec.2, ih r]
    conv_lhs => rw [← Nat.div_add_mod n p]
    exact hdiv (n / p) (n % p)
  let S : Set H :=
    { h | (∃ i : Fin p, h = (α ∘ β)^[i.val] h₀) ∨
      (∃ i : Fin p, h = β ((α ∘ β)^[i.val] h₀)) }
  have hS_closed : ∀ x y : H, (y = α x ∨ y = β x) → (x ∈ S ↔ y ∈ S) := by
    have hfwd : ∀ x y : H, (y = α x ∨ y = β x) → x ∈ S → y ∈ S := by
      intro x y hxy hx
      rcases hxy with rfl | rfl
      · rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · right
          refine ⟨⟨(i.val + p - 1) % p, Nat.mod_lt _ hp_spec.1⟩, ?_⟩
          have hnext : (α ∘ β)^[(i.val + p - 1) % p + 1] h₀ = (α ∘ β)^[i.val] h₀ := by
            rw [hmod]
            have hm : ((i.val + p - 1) % p + 1) % p = i.val := by
              rw [Nat.mod_add_mod]
              have h1 : i.val + p - 1 + 1 = i.val + p := by have := hp_spec.1; omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            rw [hm]
          have h1 : α (β ((α ∘ β)^[(i.val + p - 1) % p] h₀)) = (α ∘ β)^[i.val] h₀ := by
            simpa [Function.iterate_succ_apply'] using hnext
          have h2 := congrArg α h1
          rw [hα] at h2
          exact h2.symm
        · left
          refine ⟨⟨(i.val + 1) % p, Nat.mod_lt _ hp_spec.1⟩, ?_⟩
          rw [← hmod (i.val + 1), Function.iterate_succ_apply']
          rfl
      · rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
        · exact Or.inl ⟨i, hβ _⟩
    intro x y hxy
    refine ⟨hfwd x y hxy, ?_⟩
    rcases hxy with rfl | rfl
    · exact hfwd (α x) x (Or.inl (hα x).symm)
    · exact hfwd (β x) x (Or.inr (hβ x).symm)
  have hcover : ∀ h : H, h ∈ S := by
    intro h
    have hrel := htrans h₀ h
    have h0S : h₀ ∈ S := Or.inl ⟨⟨0, hp_spec.1⟩, rfl⟩
    have hiff : ∀ a b : H, Relation.EqvGen (fun x y : H ↦ y = α x ∨ y = β x) a b →
        (a ∈ S ↔ b ∈ S) := by
      intro a b hab
      induction hab with
      | rel x y hxy => exact hS_closed x y hxy
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hiff h₀ h hrel).1 h0S
  have hdisj : ∀ (i j : Fin p), (α ∘ β)^[i.val] h₀ ≠ β ((α ∘ β)^[j.val] h₀) := by
    intro i j h1
    have hdiff : (α ∘ β)^[(i.val + p - j.val) % p] ((α ∘ β)^[j.val] h₀) =
        β ((α ∘ β)^[j.val] h₀) := by
      rw [← Function.iterate_add_apply, hmod]
      have hm : ((i.val + p - j.val) % p + j.val) % p = i.val := by
        rw [Nat.mod_add_mod]
        have hle : j.val ≤ i.val + p := by have := j.isLt; omega
        rw [Nat.sub_add_cancel hle, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [hm]
      exact h1
    exact iterate_comp_ne_right α β hα hβ hα_ne hβ_ne _ _ hdiff
  have hcard_eq : 2 * p = Fintype.card H := by
    let φ : Fin p ⊕ Fin p → H := fun s ↦
      match s with
      | Sum.inl i => (α ∘ β)^[i.val] h₀
      | Sum.inr i => β ((α ∘ β)^[i.val] h₀)
    have hφ_inj : Function.Injective φ := by
      intro s₁ s₂ hEq
      cases s₁ with
      | inl i =>
        cases s₂ with
        | inl j => exact congrArg Sum.inl (hinj i j hEq)
        | inr j => exact absurd hEq (hdisj i j)
      | inr i =>
        cases s₂ with
        | inl j => exact absurd hEq.symm (hdisj j i)
        | inr j => exact congrArg Sum.inr (hinj i j (β.injective hEq))
    have hφ_surj : Function.Surjective φ := by
      intro h
      rcases hcover h with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
    have hbij := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    have hcard := Fintype.card_congr hbij
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  exact ⟨p, hp_spec.1, hcard_eq, hp_spec.2, hinj, hcover⟩

private def buildWalkFrom {V : Type*} {G : SimpleGraph V} {p : ℕ}
    (v : Fin p → V) (hp : 0 < p)
    (hadj : ∀ i : Fin p, G.Adj (v i) (v (nextIdx i))) :
    ∀ (k : ℕ) (hk : k < p), G.Walk (v ⟨k, hk⟩) (v ⟨0, hp⟩)
  | k, hk =>
    if hlast : k + 1 = p then
      have hnext : nextIdx ⟨k, hk⟩ = ⟨0, hp⟩ := by
        ext; rw [nextIdx_val]; simp [hlast]
      SimpleGraph.Walk.cons (hnext ▸ hadj ⟨k, hk⟩) SimpleGraph.Walk.nil
    else
      have hlt : k + 1 < p := by omega
      have hnext : nextIdx ⟨k, hk⟩ = ⟨k + 1, hlt⟩ := by
        ext; rw [nextIdx_val]; exact Nat.mod_eq_of_lt hlt
      SimpleGraph.Walk.cons (hnext ▸ hadj ⟨k, hk⟩) (buildWalkFrom v hp hadj (k + 1) hlt)
termination_by k => p - k

private lemma buildWalkFrom_length {V : Type*} {G : SimpleGraph V} {p : ℕ}
    (v : Fin p → V) (hp : 0 < p)
    (hadj : ∀ i : Fin p, G.Adj (v i) (v (nextIdx i))) :
    ∀ (k : ℕ) (hk : k < p), (buildWalkFrom v hp hadj k hk).length = p - k := by
  intro k hk
  induction hrem : p - k generalizing k with
  | zero => omega
  | succ r ih =>
    unfold buildWalkFrom
    split_ifs with hlast
    · simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
      omega
    · simp only [SimpleGraph.Walk.length_cons]
      have hlt : k + 1 < p := by omega
      rw [ih (k + 1) hlt (by omega)]

private lemma buildWalkFrom_getVert {V : Type*} {G : SimpleGraph V} {p : ℕ}
    (v : Fin p → V) (hp : 0 < p)
    (hadj : ∀ i : Fin p, G.Adj (v i) (v (nextIdx i))) :
    ∀ (k : ℕ) (hk : k < p) (j : ℕ) (hj : k + j < p),
      (buildWalkFrom v hp hadj k hk).getVert j = v ⟨k + j, hj⟩ := by
  intro k hk j hj
  induction j generalizing k with
  | zero =>
    simp
  | succ j ih =>
    unfold buildWalkFrom
    split_ifs with hlast
    · omega
    · simp only [SimpleGraph.Walk.getVert_cons_succ]
      have hlt : k + 1 < p := by omega
      have hsum : k + 1 + j = k + (j + 1) := by omega
      simpa [hsum] using ih (k + 1) hlt (by omega)

/-- Build a tube-side-swapping involution from a family of bijections between the two endpoint
fibers of each edge. -/
private def pairingOfFiberEquivs {H E : Type*} (tube : H → E) (side : H → Bool)
    (eqv : ∀ e : E, { h : H // tube h = e ∧ side h = false } ≃
      { h : H // tube h = e ∧ side h = true }) :
    Equiv.Perm H :=
  let toF : H → H := fun h ↦
    if hs : side h = false then
      (eqv (tube h) ⟨h, rfl, hs⟩).1
    else
      ((eqv (tube h)).symm ⟨h, rfl, Bool.eq_true_of_not_eq_false hs⟩).1
  have htoF_tube : ∀ h, tube (toF h) = tube h := fun h ↦ by
    dsimp only [toF]
    split_ifs with hs
    · exact (eqv (tube h) ⟨h, rfl, hs⟩).2.1
    · exact ((eqv (tube h)).symm ⟨h, rfl, Bool.eq_true_of_not_eq_false hs⟩).2.1
  have htoF_side : ∀ h, side (toF h) = !(side h) := fun h ↦ by
    dsimp only [toF]
    split_ifs with hs
    · have h1 : side (eqv (tube h) ⟨h, rfl, hs⟩).1 = true := (eqv (tube h) ⟨h, rfl, hs⟩).2.2
      rw [h1, hs]; rfl
    · have ht : side h = true := Bool.eq_true_of_not_eq_false hs
      have h1 : side ((eqv (tube h)).symm ⟨h, rfl, ht⟩).1 = false :=
        ((eqv (tube h)).symm ⟨h, rfl, ht⟩).2.2
      rw [h1, ht]; rfl
  have htoF_inv : ∀ h, toF (toF h) = h := fun h ↦ by
    have hte : tube (toF h) = tube h := htoF_tube h
    have hse : side (toF h) = !(side h) := htoF_side h
    by_cases hs : side h = false
    · have h1 : toF h = (eqv (tube h) ⟨h, rfl, hs⟩).1 := by simp [toF, hs]
      have h2 : side (toF h) = true := by rw [hse, hs]; rfl
      have h3 : toF (toF h) = ((eqv (tube (toF h))).symm ⟨toF h, rfl, h2⟩).1 := by
        simp [toF, h2]
      rw [h3]
      have hcast : ∀ (e₁ e₂ : E) (he : e₁ = e₂) (x : { y : H // tube y = e₁ ∧ side y = true }),
          ((eqv e₁).symm x).1 = ((eqv e₂).symm ⟨x.1, he ▸ x.2.1, x.2.2⟩).1 := by
        rintro e₁ _ rfl x; rfl
      rw [hcast (tube (toF h)) (tube h) hte ⟨toF h, rfl, h2⟩]
      have hsub : (⟨toF h, hte, h2⟩ : { y : H // tube y = tube h ∧ side y = true }) =
          eqv (tube h) ⟨h, rfl, hs⟩ := Subtype.ext h1
      rw [hsub, Equiv.symm_apply_apply]
    · have ht : side h = true := Bool.eq_true_of_not_eq_false hs
      have h1 : toF h = ((eqv (tube h)).symm ⟨h, rfl, ht⟩).1 := by simp [toF, ht]
      have h2 : side (toF h) = false := by rw [hse, ht]; rfl
      have h3 : toF (toF h) = (eqv (tube (toF h)) ⟨toF h, rfl, h2⟩).1 := by simp [toF, h2]
      rw [h3]
      have hcast : ∀ (e₁ e₂ : E) (he : e₁ = e₂) (x : { y : H // tube y = e₁ ∧ side y = false }),
          (eqv e₁ x).1 = (eqv e₂ ⟨x.1, he ▸ x.2.1, x.2.2⟩).1 := by
        rintro e₁ _ rfl x; rfl
      rw [hcast (tube (toF h)) (tube h) hte ⟨toF h, rfl, h2⟩]
      have hsub : (⟨toF h, hte, h2⟩ : { y : H // tube y = tube h ∧ side y = false }) =
          (eqv (tube h)).symm ⟨h, rfl, ht⟩ := Subtype.ext h1
      rw [hsub, Equiv.apply_symm_apply]
  { toFun := toF
    invFun := toF
    left_inv := htoF_inv
    right_inv := htoF_inv }

private lemma pairingOfFiberEquivs_inv {H E : Type*} (tube : H → E) (side : H → Bool)
    (eqv : ∀ e : E, { h : H // tube h = e ∧ side h = false } ≃
      { h : H // tube h = e ∧ side h = true }) (h : H) :
    pairingOfFiberEquivs tube side eqv (pairingOfFiberEquivs tube side eqv h) = h :=
  (pairingOfFiberEquivs tube side eqv).left_inv h

private lemma pairingOfFiberEquivs_tube {H E : Type*} (tube : H → E) (side : H → Bool)
    (eqv : ∀ e : E, { h : H // tube h = e ∧ side h = false } ≃
      { h : H // tube h = e ∧ side h = true }) (h : H) :
    tube (pairingOfFiberEquivs tube side eqv h) = tube h := by
  dsimp only [pairingOfFiberEquivs, Equiv.coe_fn_mk]
  split_ifs with hs
  · exact (eqv (tube h) ⟨h, rfl, hs⟩).2.1
  · exact ((eqv (tube h)).symm ⟨h, rfl, Bool.eq_true_of_not_eq_false hs⟩).2.1

private lemma pairingOfFiberEquivs_side {H E : Type*} (tube : H → E) (side : H → Bool)
    (eqv : ∀ e : E, { h : H // tube h = e ∧ side h = false } ≃
      { h : H // tube h = e ∧ side h = true }) (h : H) :
    side (pairingOfFiberEquivs tube side eqv h) = !(side h) := by
  dsimp only [pairingOfFiberEquivs, Equiv.coe_fn_mk]
  split_ifs with hs
  · rw [hs]; exact (eqv (tube h) ⟨h, rfl, hs⟩).2.2
  · have ht : side h = true := Bool.eq_true_of_not_eq_false hs
    rw [ht]; exact ((eqv (tube h)).symm ⟨h, rfl, ht⟩).2.2

/-- **Theorem 2.2** (`main.tex:251-253`) & **Section 2.2** (`main.tex:344-371`):
Given a finite connected simple graph `G` with minimum degree at least `2` and any local threading
`x` of `G`, there exists a global graph threading `T : GraphThreading G` that visits every edge
`e ∈ E(G)` exactly `x e` times (and hence has length `∑_{e ∈ E(G)} x e` and weighted length
`∑_{e ∈ E(G)} ℓ(e) x e`). -/
theorem exists_graphThreading_of_isLocalThreading {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (x : Sym2 V → ℕ) (hx : IsLocalThreading G x) :
    ∃ T : GraphThreading G,
      (∀ e ∈ G.edgeSet, walkEdgeCount T.walk e = x e) ∧
      T.walk.length = localLength G x ∧
      (∀ ℓ : Sym2 V → ℝ, walkWeightedLength T.walk ℓ = weightedLocalLength G ℓ x) := by
  classical
  -- Step 1: Construct a connected loopless junction multigraph `J(v)` at every vertex `v`.
  have hj_ex : ∀ v : V, ∃ L : List (G.neighborSet v × G.neighborSet v),
      (∀ p ∈ L, p.1 ≠ p.2) ∧
      (multigraphOfPairList L).toSimpleGraph.Connected ∧
      (∀ u : G.neighborSet v, (multigraphOfPairList L).vertexDegree u = x s(u.1, v)) ∧
      2 * L.length = ∑ u ∈ G.neighborFinset v, x s(u, v) :=
    fun v ↦ exists_junctionGraph G x hx v (hmin v)
  choose L hLne hLconn hLdeg hLlen using hj_ex
  -- Step 2: Half-edges of the threading multigraph (two half-edges per junction-graph edge).
  let H := Σ v : V, Fin (L v).length × Bool
  let vtx : H → V := fun h ↦ h.1
  let nbr : (h : H) → G.neighborSet h.1 := fun h ↦
    if h.2.2 then (L h.1)[h.2.1.val].2 else (L h.1)[h.2.1.val].1
  let tube : H → G.edgeSet := fun h ↦ ⟨s(h.1, (nbr h).1), (nbr h).2⟩
  let α : Equiv.Perm H :=
    { toFun := fun ⟨v, idx, b⟩ ↦ ⟨v, idx, !b⟩
      invFun := fun ⟨v, idx, b⟩ ↦ ⟨v, idx, !b⟩
      left_inv := fun ⟨v, idx, b⟩ ↦ by simp
      right_inv := fun ⟨v, idx, b⟩ ↦ by simp }
  have hα_inv : ∀ h : H, α (α h) = h := fun ⟨v, idx, b⟩ ↦ by simp [α]
  have hα_ne : ∀ h : H, α h ≠ h := by
    rintro ⟨v, idx, b⟩ heq
    have hb : (!b : Bool) = b := by
      simpa [α] using congrArg (fun h : H ↦ h.2.2) heq
    cases b <;> simp at hb
  have hα_vtx : ∀ h : H, vtx (α h) = vtx h := fun _ ↦ rfl
  have hα_nbr_ne : ∀ h : H, (nbr (α h)).1 ≠ (nbr h).1 := by
    rintro ⟨v, idx, b⟩ heq
    have hne := hLne v (L v)[idx.val] (List.getElem_mem idx.isLt)
    cases b
    · exact hne (Subtype.ext heq.symm)
    · exact hne (Subtype.ext heq)
  have hα_tube_ne : ∀ h : H, tube (α h) ≠ tube h := by
    intro h heq
    have hs : s(h.1, (nbr (α h)).1) = s(h.1, (nbr h).1) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.1 hs with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hα_nbr_ne h h2
    · exact G.ne_of_adj (nbr h).2 h1
  -- Cardinality of half-edges at `(v, u)` equals `x s(u, v)`.
  have hcard_fiber : ∀ (v : V) (u : G.neighborSet v),
      (Finset.univ.filter (fun h : H ↦ h.1 = v ∧ tube h = ⟨s(v, u.1), u.2⟩)).card =
        x s(u.1, v) := by
    intro v u
    have hdeg := hLdeg v u
    rw [multigraphOfPairList_vertexDegree] at hdeg
    rw [← hdeg, pairListDeg_eq]
    have hsplit : Finset.univ.filter (fun h : H ↦ h.1 = v ∧ tube h = ⟨s(v, u.1), u.2⟩) =
        (Finset.univ.filter (fun h : H ↦ h.1 = v ∧ h.2.2 = false ∧
          tube h = ⟨s(v, u.1), u.2⟩)) ∪
        (Finset.univ.filter (fun h : H ↦ h.1 = v ∧ h.2.2 = true ∧
          tube h = ⟨s(v, u.1), u.2⟩)) := by
      ext h
      cases hb : h.2.2 <;> simp [hb]
    have hdisj : Disjoint
        (Finset.univ.filter (fun h : H ↦ h.1 = v ∧ h.2.2 = false ∧
          tube h = ⟨s(v, u.1), u.2⟩))
        (Finset.univ.filter (fun h : H ↦ h.1 = v ∧ h.2.2 = true ∧
          tube h = ⟨s(v, u.1), u.2⟩)) := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      have hb1 := (Finset.mem_filter.1 h1).2.2.1
      have hb2 := (Finset.mem_filter.1 h2).2.2.1
      rw [hb1] at hb2; contradiction
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hcnt : ∀ (b : Bool),
        (Finset.univ.filter (fun h : H ↦ h.1 = v ∧ h.2.2 = b ∧
          tube h = ⟨s(v, u.1), u.2⟩)).card =
        ((L v).filter (fun p ↦ (if b then p.2 else p.1) = u)).length := by
      intro b
      have hof : L v = List.ofFn (fun k : Fin (L v).length ↦ (L v)[k.val]) := by
        apply List.ext_getElem <;> simp
      conv_rhs => rw [hof]
      rw [List.ofFn_eq_map, List.filter_map, List.length_map]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (L v).length).filter _)]
      refine Finset.card_bij
        (fun h (hh : h ∈ Finset.univ.filter
          (fun h : H ↦ h.1 = v ∧ h.2.2 = b ∧ tube h = ⟨s(v, u.1), u.2⟩)) ↦
          Fin.cast (by rw [(Finset.mem_filter.1 hh).2.1]) h.2.1) ?_ ?_ ?_
      · intro h hh
        rcases h with ⟨v', idx, b'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        rcases hh with ⟨rfl, rfl, htube⟩
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Function.comp_apply, decide_eq_true_eq, Fin.cast_refl]
        have hs : s(v', (if b' then (L v')[idx.val].2 else (L v')[idx.val].1).1) = s(v', u.1) :=
          congrArg Subtype.val htube
        rcases Sym2.eq_iff.1 hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · exact absurd h1 (G.ne_of_adj u.2)
      · intro h₁ hh₁ h₂ hh₂ hEq
        rcases h₁ with ⟨v₁, idx₁, b₁⟩
        rcases h₂ with ⟨v₂, idx₂, b₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ hh₂
        rcases hh₁ with ⟨rfl, rfl, _⟩
        rcases hh₂ with ⟨rfl, rfl, _⟩
        have hidx : idx₁ = idx₂ := Fin.ext (congrArg Fin.val hEq)
        subst hidx; rfl
      · intro k hk
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Function.comp_apply, decide_eq_true_eq] at hk
        refine ⟨⟨v, k, b⟩, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Subtype.ext (by
          change s(v, (if b then (L v)[k.val].2 else (L v)[k.val].1).1) = s(v, u.1)
          rw [hk])
    have hfalse := hcnt false
    have htrue := hcnt true
    simp only [Bool.false_eq_true, ↓reduceIte] at hfalse htrue
    rw [hfalse, htrue]
  -- Step 3: Valid tube-pairings `β` (side-swapping involutions preserving `tube`).
  let IsValidPairing (β : Equiv.Perm H) : Prop :=
    (∀ h, β (β h) = h) ∧ (∀ h, tube (β h) = tube h) ∧ (∀ h, vtx (β h) ≠ vtx h)
  have hvalid_ex : ∃ β : Equiv.Perm H, IsValidPairing β := by
    have hchoose : ∀ e : G.edgeSet, ∃ p : V × V, s(p.1, p.2) = e.1 ∧ G.Adj p.1 p.2 := by
      rintro ⟨e, he⟩
      rcases e with ⟨a, b⟩
      exact ⟨(a, b), rfl, he⟩
    choose ep hep_eq hep_adj using hchoose
    let side : H → Bool := fun h ↦ decide (h.1 = (ep (tube h)).2)
    have hside_iff_false : ∀ (e : G.edgeSet) (h : H),
        tube h = e → (side h = false ↔ h.1 = (ep e).1) := by
      intro e h hte
      have hne : (ep e).1 ≠ (ep e).2 := G.ne_of_adj (hep_adj e)
      have hmem : h.1 ∈ (ep e).1 :: [(ep e).2] := by
        have hm : h.1 ∈ e.1 := hte ▸ Sym2.mem_mk_left h.1 (nbr h).1
        rw [← hep_eq e, Sym2.mem_iff] at hm
        simpa using hm
      dsimp only [side]
      rw [hte]
      simp only [decide_eq_false_iff_not]
      rcases List.mem_cons.1 hmem with h1 | h2
      · rw [h1]; exact ⟨fun _ ↦ rfl, fun _ ↦ hne⟩
      · have h2' : h.1 = (ep e).2 := by simpa using h2
        rw [h2']; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h.symm hne⟩
    have hside_iff_true : ∀ (e : G.edgeSet) (h : H),
        tube h = e → (side h = true ↔ h.1 = (ep e).2) := by
      intro e h hte
      dsimp only [side]
      rw [hte, decide_eq_true_eq]
    have hfiber_eqv : ∀ e : G.edgeSet,
        { h : H // tube h = e ∧ side h = false } ≃
        { h : H // tube h = e ∧ side h = true } := by
      intro e
      apply Fintype.equivOfCardEq
      have h1 : Fintype.card { h : H // tube h = e ∧ side h = false } = x e.1 := by
        rw [Fintype.card_subtype]
        have hEq : Finset.univ.filter (fun h : H ↦ tube h = e ∧ side h = false) =
            Finset.univ.filter (fun h : H ↦ h.1 = (ep e).1 ∧
              tube h = ⟨s((ep e).1, (ep e).2), hep_adj e⟩) := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨s((ep e).1, (ep e).2), hep_adj e⟩ : G.edgeSet) = e :=
            Subtype.ext (hep_eq e)
          rw [heq]
          constructor
          · rintro ⟨hte, hsf⟩; exact ⟨(hside_iff_false e h hte).1 hsf, hte⟩
          · rintro ⟨hv, hte⟩; exact ⟨hte, (hside_iff_false e h hte).2 hv⟩
        rw [hEq, hcard_fiber (ep e).1 ⟨(ep e).2, hep_adj e⟩, Sym2.eq_swap, hep_eq e]
      have h2 : Fintype.card { h : H // tube h = e ∧ side h = true } = x e.1 := by
        rw [Fintype.card_subtype]
        have hEq : Finset.univ.filter (fun h : H ↦ tube h = e ∧ side h = true) =
            Finset.univ.filter (fun h : H ↦ h.1 = (ep e).2 ∧
              tube h = ⟨s((ep e).2, (ep e).1), (hep_adj e).symm⟩) := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨s((ep e).2, (ep e).1), (hep_adj e).symm⟩ : G.edgeSet) = e :=
            Subtype.ext ((Sym2.eq_swap).trans (hep_eq e))
          rw [heq]
          constructor
          · rintro ⟨hte, hst⟩; exact ⟨(hside_iff_true e h hte).1 hst, hte⟩
          · rintro ⟨hv, hte⟩; exact ⟨hte, (hside_iff_true e h hte).2 hv⟩
        rw [hEq, hcard_fiber (ep e).2 ⟨(ep e).1, (hep_adj e).symm⟩, hep_eq e]
      rw [h1, h2]
    let β₀ := pairingOfFiberEquivs tube side hfiber_eqv
    refine ⟨β₀, pairingOfFiberEquivs_inv tube side hfiber_eqv,
      pairingOfFiberEquivs_tube tube side hfiber_eqv, fun h heq ↦ ?_⟩
    have hs_eq : side (β₀ h) = side h := by
      dsimp only [side]
      rw [pairingOfFiberEquivs_tube tube side hfiber_eqv h]
      exact congrArg (fun v ↦ decide (v = (ep (tube h)).2)) heq
    have hs_ne : side (β₀ h) = !(side h) := pairingOfFiberEquivs_side tube side hfiber_eqv h
    rw [hs_eq] at hs_ne
    cases hb : side h <;> simp [hb] at hs_ne
  -- Step 4: Minimize the number of `⟨α, β⟩`-orbits among valid pairings `β`.
  let Rel (β : Equiv.Perm H) : H → H → Prop :=
    Relation.EqvGen (fun x y : H ↦ y = α x ∨ y = β x)
  let sRel (β : Equiv.Perm H) : Setoid H := ⟨Rel β, Relation.EqvGen.is_equivalence _⟩
  let numOrbits (β : Equiv.Perm H) : ℕ := Fintype.card (Quotient (sRel β))
  have hmin_ex : ∃ n : ℕ, ∃ β : Equiv.Perm H, IsValidPairing β ∧ numOrbits β = n := by
    rcases hvalid_ex with ⟨β₀, hβ₀⟩
    exact ⟨numOrbits β₀, β₀, hβ₀, rfl⟩
  obtain ⟨β, hβ_valid, hβ_orbits⟩ := Nat.find_spec hmin_ex
  have hβ_inv : ∀ h, β (β h) = h := hβ_valid.1
  have hβ_tube : ∀ h, tube (β h) = tube h := hβ_valid.2.1
  have hβ_vtx_ne : ∀ h, vtx (β h) ≠ vtx h := hβ_valid.2.2
  have hβ_ne : ∀ h, β h ≠ h := fun h heq ↦ hβ_vtx_ne h (congrArg vtx heq)
  have htrans : ∀ h₁ h₂ : H, Rel β h₁ h₂ := by
    by_contra hnot
    push Not at hnot
    have hsplit_ex : ∃ h₁ h₂ : H, tube h₁ = tube h₂ ∧ vtx h₁ = vtx h₂ ∧ ¬ Rel β h₁ h₂ := by
      by_contra hall
      push Not at hall
      have hsame_tube : ∀ h₁ h₂ : H, tube h₁ = tube h₂ → Rel β h₁ h₂ := by
        intro h₁ h₂ ht
        by_cases hv : vtx h₁ = vtx h₂
        · exact hall h₁ h₂ ht hv
        · have hv' : vtx (β h₁) = vtx h₂ := by
            have hmem1 : vtx (β h₁) ∈ (tube h₁).1 := by
              rw [← hβ_tube h₁]; exact Sym2.mem_mk_left _ _
            have hmem2 : vtx h₁ ∈ (tube h₁).1 := Sym2.mem_mk_left _ _
            have hmem3 : vtx h₂ ∈ (tube h₁).1 := ht ▸ Sym2.mem_mk_left _ _
            have hne1 := hβ_vtx_ne h₁
            generalize hte : (tube h₁).1 = e at hmem1 hmem2 hmem3
            rcases e with ⟨a, b⟩
            simp only [Sym2.mem_iff] at hmem1 hmem2 hmem3
            rcases hmem1 with h1a | h1b <;> rcases hmem2 with h2a | h2b <;>
              rcases hmem3 with h3a | h3b
            · exact absurd (h1a.trans h2a.symm) hne1
            · exact absurd (h1a.trans h2a.symm) hne1
            · exact h1a.trans h3a.symm
            · exact absurd (h2b.trans h3b.symm) hv
            · exact absurd (h2a.trans h3a.symm) hv
            · exact h1b.trans h3b.symm
            · exact absurd (h1b.trans h2b.symm) hne1
            · exact absurd (h1b.trans h2b.symm) hne1
          exact Relation.EqvGen.trans _ (β h₁) _
            (Relation.EqvGen.rel _ _ (Or.inr rfl))
            (hall (β h₁) h₂ ((hβ_tube h₁).trans ht) hv')
      have hmem_fiber : ∀ (v : V) (u : G.neighborSet v),
          ∃ h : H, h.1 = v ∧ tube h = ⟨s(v, u.1), u.2⟩ := by
        intro v u
        have hpos : 0 < (Finset.univ.filter (fun h : H ↦
            h.1 = v ∧ tube h = ⟨s(v, u.1), u.2⟩)).card := by
          rw [hcard_fiber v u]
          have := hx.c1 u.1 v u.2.symm
          omega
        rcases Finset.card_pos.1 hpos with ⟨h, hh⟩
        exact ⟨h, (Finset.mem_filter.1 hh).2⟩
      have hsame_vtx : ∀ (v : V) (u₁ u₂ : G.neighborSet v) (h₁ h₂ : H),
          tube h₁ = ⟨s(v, u₁.1), u₁.2⟩ → tube h₂ = ⟨s(v, u₂.1), u₂.2⟩ → Rel β h₁ h₂ := by
        intro v u₁ u₂
        obtain ⟨p⟩ := (hLconn v) u₁ u₂
        induction p with
        | nil =>
          intro h₁ h₂ ht1 ht2
          exact hsame_tube h₁ h₂ (ht1.trans ht2.symm)
        | @cons a b c hab _ ih =>
          intro h₁ h₂ ht1 ht2
          obtain ⟨k, hk⟩ := ((multigraphOfPairList (L v)).adj_iff.1
            ((multigraphOfPairList (L v)).toSimpleGraph_adj.1 hab)).2
          rw [multigraphOfPairList_ends] at hk
          let hk0 : H := ⟨v, k, false⟩
          let hk1 : H := ⟨v, k, true⟩
          have hα01 : α hk0 = hk1 := rfl
          have hpair : (tube hk0 = ⟨s(v, a.1), a.2⟩ ∧ tube hk1 = ⟨s(v, b.1), b.2⟩) ∨
              (tube hk0 = ⟨s(v, b.1), b.2⟩ ∧ tube hk1 = ⟨s(v, a.1), a.2⟩) := by
            rcases Sym2.eq_iff.1 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              exact ⟨Subtype.ext (by change s(v, (L v)[k.val].1.1) = s(v, a.1); rw [h1]),
                Subtype.ext (by change s(v, (L v)[k.val].2.1) = s(v, b.1); rw [h2])⟩
            · right
              exact ⟨Subtype.ext (by change s(v, (L v)[k.val].1.1) = s(v, b.1); rw [h1]),
                Subtype.ext (by change s(v, (L v)[k.val].2.1) = s(v, a.1); rw [h2])⟩
          rcases hpair with ⟨h0a, h1b⟩ | ⟨h0b, h1a⟩
          · exact Relation.EqvGen.trans _ hk0 _ (hsame_tube h₁ hk0 (ht1.trans h0a.symm))
              (Relation.EqvGen.trans _ hk1 _ (Relation.EqvGen.rel _ _ (Or.inl hα01.symm))
                (ih hk1 h₂ h1b ht2))
          · exact Relation.EqvGen.trans _ hk1 _ (hsame_tube h₁ hk1 (ht1.trans h1a.symm))
              (Relation.EqvGen.trans _ hk0 _
                (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl hα01.symm)))
                (ih hk0 h₂ h0b ht2))
      have hall_rel : ∀ h₁ h₂ : H, Rel β h₁ h₂ := by
        intro h₁ h₂
        have hwalk_rel : ∀ {u w : V} (p : G.Walk u w) (x₁ x₂ : H),
            x₁.1 = u → x₂.1 = w → Rel β x₁ x₂ := by
          intro u w p
          induction p with
          | nil =>
            rintro ⟨u₁, idx₁, b₁⟩ ⟨u₂, idx₂, b₂⟩ hx1 hx2
            dsimp at hx1 hx2
            cases hx1; cases hx2
            exact hsame_vtx _ (nbr ⟨_, idx₁, b₁⟩) (nbr ⟨_, idx₂, b₂⟩)
              ⟨_, idx₁, b₁⟩ ⟨_, idx₂, b₂⟩ rfl rfl
          | @cons a b c hab _ ih =>
            rintro ⟨u₁, idx₁, b₁⟩ x₂ hx1 hx2
            dsimp at hx1
            cases hx1
            obtain ⟨hm, _, hmt⟩ := hmem_fiber a ⟨b, hab⟩
            obtain ⟨hm', hm'v, hmt'⟩ := hmem_fiber b ⟨a, hab.symm⟩
            have hr1 : Rel β ⟨a, idx₁, b₁⟩ hm :=
              hsame_vtx a (nbr ⟨a, idx₁, b₁⟩) ⟨b, hab⟩ ⟨a, idx₁, b₁⟩ hm rfl hmt
            have hr2 : Rel β hm hm' := hsame_tube hm hm' (by
              rw [hmt, hmt']; exact Subtype.ext Sym2.eq_swap)
            have hr3 : Rel β hm' x₂ := ih hm' x₂ hm'v hx2
            exact Relation.EqvGen.trans _ _ _ hr1 (Relation.EqvGen.trans _ _ _ hr2 hr3)
        obtain ⟨p⟩ := hconn h₁.1 h₂.1
        exact hwalk_rel p h₁ h₂ rfl rfl
      rcases hnot with ⟨h₁, h₂, hnr⟩
      exact hnr (hall_rel h₁ h₂)
    rcases hsplit_ex with ⟨h₁, h₂, htube_eq, hvtx_eq, hnot_rel⟩
    let τ : Equiv.Perm H := Equiv.swap h₁ h₂
    let β' : Equiv.Perm H := τ.trans (β.trans τ)
    have hτ_inv : ∀ h, τ (τ h) = h := fun h ↦ Equiv.swap_apply_self h₁ h₂ h
    have hτ_tube : ∀ h, tube (τ h) = tube h := by
      intro h
      dsimp only [τ]
      by_cases h1 : h = h₁
      · rw [h1, Equiv.swap_apply_left]; exact htube_eq.symm
      · by_cases h2 : h = h₂
        · rw [h2, Equiv.swap_apply_right]; exact htube_eq
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hτ_vtx : ∀ h, vtx (τ h) = vtx h := by
      intro h
      dsimp only [τ]
      by_cases h1 : h = h₁
      · rw [h1, Equiv.swap_apply_left]; exact hvtx_eq.symm
      · by_cases h2 : h = h₂
        · rw [h2, Equiv.swap_apply_right]; exact hvtx_eq
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hβ'_valid : IsValidPairing β' := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · simp only [β', Equiv.trans_apply, hτ_inv, hβ_inv]
      · simp only [β', Equiv.trans_apply, hτ_tube, hβ_tube]
      · simp only [β', Equiv.trans_apply]
        rw [hτ_vtx (β (τ h)), ← hτ_vtx h]
        exact hβ_vtx_ne (τ h)
    have hβ2_ne : β h₂ ≠ h₁ ∧ β h₂ ≠ h₂ :=
      ⟨fun heq ↦ hnot_rel (heq ▸ Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (Or.inr rfl))), hβ_ne h₂⟩
    have hβ'_eq : ∀ z : H, z ≠ h₁ → z ≠ h₂ → z ≠ β h₁ → z ≠ β h₂ → β' z = β z := by
      intro z hz1 hz2 hzb1 hzb2
      have hτz : τ z = z := Equiv.swap_apply_of_ne_of_ne hz1 hz2
      have hβz1 : β z ≠ h₁ := fun h ↦ hzb1 (by rw [← h, hβ_inv])
      have hβz2 : β z ≠ h₂ := fun h ↦ hzb2 (by rw [← h, hβ_inv])
      simp only [β', Equiv.trans_apply, hτz]
      exact Equiv.swap_apply_of_ne_of_ne hβz1 hβz2
    have hβ'_h1 : β' h₁ = β h₂ := by
      simp only [β', Equiv.trans_apply, τ, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hβ2_ne.1 hβ2_ne.2
    have harc : ∀ x : H, (x = h₁ ∨ x = h₂) → Rel β' (β x) x := by
      intro x hx12
      have hpos_x := exists_pos_period α β x
      let k := Nat.find hpos_x
      have hk_spec : 0 < k ∧ (α ∘ β)^[k] x = x := Nat.find_spec hpos_x
      have hk_min : ∀ n, 0 < n → n < k → (α ∘ β)^[n] x ≠ x :=
        fun n hn hlt heq ↦ Nat.find_min hpos_x hlt ⟨hn, heq⟩
      have hwalk : ∀ m : ℕ, 1 ≤ m → m ≤ k → Rel β' (β x) ((α ∘ β)^[m] x) := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
          intro _ hmle
          cases m with
          | zero =>
            exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          | succ m' =>
            have hprev := ih (by omega) (by omega)
            let z := (α ∘ β)^[m' + 1] x
            have hz_rel_x : Rel β x z := by
              have hstep_rel : ∀ t : ℕ, Rel β x ((α ∘ β)^[t] x) := by
                intro t
                induction t with
                | zero => exact Relation.EqvGen.refl x
                | succ t iht =>
                  rw [Function.iterate_succ_apply']
                  exact Relation.EqvGen.trans _ _ _ iht
                    (Relation.EqvGen.trans _ (β ((α ∘ β)^[t] x)) _
                      (Relation.EqvGen.rel _ _ (Or.inr rfl))
                      (Relation.EqvGen.rel _ _ (Or.inl rfl)))
              exact hstep_rel (m' + 1)
            have hz_ne_x : z ≠ x := hk_min (m' + 1) (by omega) (by omega)
            have hz_ne_βx : z ≠ β x :=
              iterate_comp_ne_right α β hα_inv hβ_inv hα_ne hβ_ne (m' + 1) x
            have hz_avoid : z ≠ h₁ ∧ z ≠ h₂ ∧ z ≠ β h₁ ∧ z ≠ β h₂ := by
              rcases hx12 with hx1 | hx2
              · subst hx1
                refine ⟨hz_ne_x, fun heq ↦ hnot_rel (heq ▸ hz_rel_x), hz_ne_βx,
                  fun heq ↦ hnot_rel (Relation.EqvGen.trans _ (β h₂) _
                    (heq ▸ hz_rel_x) (Relation.EqvGen.symm _ _
                      (Relation.EqvGen.rel _ _ (Or.inr rfl))))⟩
              · subst hx2
                refine ⟨fun heq ↦ hnot_rel (Relation.EqvGen.symm _ _ (heq ▸ hz_rel_x)),
                  hz_ne_x,
                  fun heq ↦ hnot_rel (Relation.EqvGen.trans _ (β h₁) _
                    (Relation.EqvGen.rel _ _ (Or.inr rfl))
                    (Relation.EqvGen.symm _ _ (heq ▸ hz_rel_x))),
                  hz_ne_βx⟩
            have hβ'z : β' z = β z :=
              hβ'_eq z hz_avoid.1 hz_avoid.2.1 hz_avoid.2.2.1 hz_avoid.2.2.2
            have hstep : Rel β' z ((α ∘ β)^[m' + 2] x) := by
              rw [Function.iterate_succ_apply']
              exact Relation.EqvGen.trans _ (β' z) _
                (Relation.EqvGen.rel _ _ (Or.inr rfl))
                (by rw [hβ'z]; exact Relation.EqvGen.rel _ _ (Or.inl rfl))
            exact Relation.EqvGen.trans _ z _ hprev hstep
      have hwk := hwalk k hk_spec.1 le_rfl
      rwa [hk_spec.2] at hwk
    have hrel_mono : ∀ a b : H, Rel β a b → Rel β' a b := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
        · by_cases hx1 : x = h₁
          · rw [hx1]; exact Relation.EqvGen.symm _ _ (harc h₁ (Or.inl rfl))
          · by_cases hx2 : x = h₂
            · rw [hx2]; exact Relation.EqvGen.symm _ _ (harc h₂ (Or.inr rfl))
            · by_cases hxb1 : x = β h₁
              · rw [hxb1, hβ_inv]; exact harc h₁ (Or.inl rfl)
              · by_cases hxb2 : x = β h₂
                · rw [hxb2, hβ_inv]; exact harc h₂ (Or.inr rfl)
                · rw [← hβ'_eq x hx1 hx2 hxb1 hxb2]
                  exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      | refl x => exact Relation.EqvGen.refl x
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hrel'_12 : Rel β' h₁ h₂ :=
      Relation.EqvGen.trans _ (β h₂) _
        (hβ'_h1 ▸ Relation.EqvGen.rel _ _ (Or.inr rfl))
        (harc h₂ (Or.inr rfl))
    let qmap : Quotient (sRel β) → Quotient (sRel β') :=
      Quotient.lift (Quotient.mk (sRel β')) fun a b hab ↦ Quotient.sound (hrel_mono a b hab)
    have hq_surj : Function.Surjective qmap := by
      intro q
      induction q using Quotient.ind with
      | _ h => exact ⟨Quotient.mk (sRel β) h, rfl⟩
    have hq_not_inj : ¬ Function.Injective qmap := by
      intro hinj
      have heq_q : qmap (Quotient.mk (sRel β) h₁) = qmap (Quotient.mk (sRel β) h₂) :=
        Quotient.sound hrel'_12
      have h12 : Quotient.mk (sRel β) h₁ = Quotient.mk (sRel β) h₂ := hinj heq_q
      have hrel12 : Rel β h₁ h₂ := Quotient.exact h12
      exact hnot_rel hrel12
    have hlt_orbits : numOrbits β' < numOrbits β :=
      Fintype.card_lt_of_surjective_not_injective qmap hq_surj hq_not_inj
    rw [hβ_orbits] at hlt_orbits
    exact Nat.find_min hmin_ex hlt_orbits ⟨β', hβ'_valid, rfl⟩
  -- Step 5: Extract the single alternating Eulerian cycle and build the closed walk in `G`.
  have hH_nonempty : Nonempty H := by
    obtain ⟨v₀⟩ := hconn.nonempty
    have hdeg0 : 0 < G.degree v₀ := by have := hmin v₀; omega
    obtain ⟨u₀, hu₀⟩ := (SimpleGraph.degree_pos_iff_exists_adj G v₀).1 hdeg0
    have hpos : 0 < (Finset.univ.filter (fun h : H ↦
        h.1 = v₀ ∧ tube h = ⟨s(v₀, u₀), hu₀⟩)).card := by
      rw [hcard_fiber v₀ ⟨u₀, hu₀⟩]
      have h1 : 1 ≤ x s(u₀, v₀) := hx.c1 u₀ v₀ hu₀.symm
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one h1
    obtain ⟨h₀, _⟩ := Finset.card_pos.1 hpos
    exact ⟨h₀⟩
  obtain ⟨h₀⟩ := hH_nonempty
  obtain ⟨p, hp_pos, _, hp_cyc, hp_inj, hp_cover⟩ :=
    orbit_period_and_partition α β hα_inv hβ_inv hα_ne hβ_ne htrans h₀
  let cyc : Fin p → H := fun i ↦ (α ∘ β)^[i.val] h₀
  have hcyc_next : ∀ i : Fin p, cyc (nextIdx i) = α (β (cyc i)) := by
    intro i
    dsimp only [cyc]
    rw [nextIdx_val]
    by_cases hlast : i.val + 1 = p
    · rw [hlast, Nat.mod_self]
      have h1 : (α ∘ β)^[i.val + 1] h₀ = α (β ((α ∘ β)^[i.val] h₀)) := by
        rw [Function.iterate_succ_apply']; rfl
      rw [← h1, hlast, hp_cyc]; rfl
    · have hlt : i.val + 1 < p := by have := i.isLt; omega
      rw [Nat.mod_eq_of_lt hlt, Function.iterate_succ_apply']; rfl
  have hvtx_β_eq : ∀ h : H, vtx (β h) = (nbr h).1 := by
    intro h
    have hmem : vtx (β h) ∈ (tube h).1 := by
      rw [← hβ_tube h]; exact Sym2.mem_mk_left _ _
    change vtx (β h) ∈ s(h.1, (nbr h).1) at hmem
    rcases Sym2.mem_iff.1 hmem with heq | heq
    · exact absurd heq (hβ_vtx_ne h)
    · exact heq
  have hadj_cyc : ∀ i : Fin p, G.Adj (vtx (cyc i)) (vtx (cyc (nextIdx i))) := by
    intro i
    rw [hcyc_next i, hα_vtx, hvtx_β_eq]
    exact (nbr (cyc i)).2
  let w : G.Walk (vtx (cyc ⟨0, hp_pos⟩)) (vtx (cyc ⟨0, hp_pos⟩)) :=
    buildWalkFrom (fun i ↦ vtx (cyc i)) hp_pos hadj_cyc 0 hp_pos
  have hw_len : w.length = p := by
    simpa [w] using buildWalkFrom_length (fun i ↦ vtx (cyc i)) hp_pos hadj_cyc 0 hp_pos
  have hw_getVert : ∀ i : Fin p, w.getVert i.val = vtx (cyc i) := by
    intro i
    simpa [w] using
      buildWalkFrom_getVert (fun i ↦ vtx (cyc i)) hp_pos hadj_cyc 0 hp_pos i.val (by omega)
  have hcast_next : ∀ i : Fin w.length,
      (nextIdx i).val = (nextIdx (Fin.cast hw_len i)).val :=
    nextIdx_cast_val hw_len
  have hcast_next2 : ∀ i : Fin w.length,
      (nextIdx (nextIdx i)).val = (nextIdx (nextIdx (Fin.cast hw_len i))).val :=
    nextIdx_nextIdx_cast_val hw_len
  have hcyc_ne_β : ∀ i j : Fin p, cyc i ≠ β (cyc j) := by
    intro i j heq
    have hdiff : (α ∘ β)^[(i.val + p - j.val) % p] (cyc j) = β (cyc j) := by
      have hmod : ∀ n : ℕ, (α ∘ β)^[n] h₀ = (α ∘ β)^[n % p] h₀ := by
        intro n
        have hdiv : ∀ q r : ℕ, (α ∘ β)^[p * q + r] h₀ = (α ∘ β)^[r] h₀ := by
          intro q
          induction q with
          | zero => intro r; simp
          | succ q ih =>
            intro r
            have hEq : p * (q + 1) + r = (p * q + r) + p := by
              rw [Nat.mul_succ]; omega
            rw [hEq, Function.iterate_add_apply, hp_cyc, ih r]
        conv_lhs => rw [← Nat.div_add_mod n p]
        exact hdiv (n / p) (n % p)
      dsimp only [cyc]
      rw [← Function.iterate_add_apply, hmod]
      have hm : ((i.val + p - j.val) % p + j.val) % p = i.val := by
        rw [Nat.mod_add_mod]
        have hle : j.val ≤ i.val + p := by have := j.isLt; omega
        rw [Nat.sub_add_cancel hle, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [hm]
      exact heq
    exact iterate_comp_ne_right α β hα_inv hβ_inv hα_ne hβ_ne _ _ hdiff
  have hw_count : ∀ e ∈ G.edgeSet, walkEdgeCount w e = x e := by
    intro e he
    rw [walkEdgeCount_eq_card_filter]
    have hstep_tube : ∀ i : Fin w.length,
        s(w.getVert i.val, w.getVert (nextIdx i).val) =
          (tube (cyc (Fin.cast hw_len i))).1 := by
      intro i
      let j : Fin p := Fin.cast hw_len i
      have hj1 : w.getVert i.val = vtx (cyc j) := hw_getVert j
      have hj2 : w.getVert (nextIdx i).val = vtx (cyc (nextIdx j)) := by
        rw [hcast_next i]; exact hw_getVert (nextIdx j)
      rw [hj1, hj2, hcyc_next j, hα_vtx, hvtx_β_eq]
    rcases e with ⟨a, b⟩
    have hab : G.Adj a b := he
    have hside_card :
        (Finset.univ.filter (fun h : H ↦ h.1 = a ∧ tube h = ⟨s(a, b), hab⟩)).card = x s(a, b) :=
      (hcard_fiber a ⟨b, hab⟩).trans (congrArg x Sym2.eq_swap)
    rw [← hside_card]
    refine Finset.card_bij
      (fun i _ ↦
        if (cyc (Fin.cast hw_len i)).1 = a then cyc (Fin.cast hw_len i)
        else β (cyc (Fin.cast hw_len i))) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have ht : tube (cyc (Fin.cast hw_len i)) = ⟨s(a, b), hab⟩ :=
        Subtype.ext ((hstep_tube i).symm.trans hi)
      split_ifs with h1
      · exact ⟨h1, ht⟩
      · have hmem : (cyc (Fin.cast hw_len i)).1 ∈ s(a, b) := by
          have hm : (cyc (Fin.cast hw_len i)).1 ∈ (tube (cyc (Fin.cast hw_len i))).1 :=
            Sym2.mem_mk_left _ _
          rw [ht] at hm
          exact hm
        have h2 : (cyc (Fin.cast hw_len i)).1 = b := (Sym2.mem_iff.1 hmem).resolve_left h1
        have h3 : (β (cyc (Fin.cast hw_len i))).1 ∈ s(a, b) := by
          have hm : (β (cyc (Fin.cast hw_len i))).1 ∈ (tube (β (cyc (Fin.cast hw_len i)))).1 :=
            Sym2.mem_mk_left _ _
          rw [hβ_tube, ht] at hm
          exact hm
        have h4 : (β (cyc (Fin.cast hw_len i))).1 = a := by
          rcases Sym2.mem_iff.1 h3 with ha | hb
          · exact ha
          · exact absurd (hb.trans h2.symm) (hβ_vtx_ne _)
        exact ⟨h4, (hβ_tube _).trans ht⟩
    · intro i₁ _ i₂ _ hEq
      have hcast_eq : Fin.cast hw_len i₁ = Fin.cast hw_len i₂ := by
        split_ifs at hEq with h1 h2 h2
        · exact hp_inj _ _ hEq
        · exact absurd hEq (hcyc_ne_β _ _)
        · exact absurd hEq.symm (hcyc_ne_β _ _)
        · exact hp_inj _ _ (β.injective hEq)
      exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) hcast_eq)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      rcases hh with ⟨ha, htube⟩
      rcases hp_cover h with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hcc : Fin.cast hw_len (Fin.cast hw_len.symm j) = j := by ext; rfl
        refine ⟨Fin.cast hw_len.symm j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hstep_tube, hcc]
          exact congrArg Subtype.val htube
        · rw [hcc]; simp [cyc, ha]
      · have hcc : Fin.cast hw_len (Fin.cast hw_len.symm j) = j := by ext; rfl
        refine ⟨Fin.cast hw_len.symm j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hstep_tube, hcc]
          have ht' : tube (cyc j) = ⟨s(a, b), hab⟩ := by
            rw [← hβ_tube]; exact htube
          exact congrArg Subtype.val ht'
        · have hne : (cyc j).1 ≠ a := by
            rw [← ha]; exact (hβ_vtx_ne _).symm
          rw [hcc]; simp [hne, cyc]
  have hw_nouturn : ∀ i : Fin w.length,
      w.getVert i.val ≠ w.getVert (nextIdx (nextIdx i)).val := by
    intro i heq
    let j : Fin p := Fin.cast hw_len i
    have hj0 : w.getVert i.val = vtx (cyc j) := hw_getVert j
    have hj2 : w.getVert (nextIdx (nextIdx i)).val = vtx (cyc (nextIdx (nextIdx j))) := by
      rw [hcast_next2 i]; exact hw_getVert (nextIdx (nextIdx j))
    rw [hj0, hj2] at heq
    have htube_eq : tube (cyc j) = tube (cyc (nextIdx j)) := by
      apply Subtype.ext
      have h1 : (tube (cyc j)).1 = s(vtx (cyc j), vtx (cyc (nextIdx j))) := by
        rw [hcyc_next j, hα_vtx, hvtx_β_eq]
      have h2 : (tube (cyc (nextIdx j))).1 =
          s(vtx (cyc (nextIdx j)), vtx (cyc (nextIdx (nextIdx j)))) := by
        rw [hcyc_next (nextIdx j), hα_vtx, hvtx_β_eq]
      rw [h1, h2, ← heq, Sym2.eq_swap]
    have hbad : tube (α (β (cyc j))) = tube (β (cyc j)) := by
      rw [← hcyc_next j, hβ_tube, htube_eq]
    exact hα_tube_ne (β (cyc j)) hbad
  have hw_jconn : ∀ v : V, (junctionGraph w v).toSimpleGraph.Connected := by
    intro v
    refine (hLconn v).mono ?_
    intro a b hab
    obtain ⟨k, hk⟩ := ((multigraphOfPairList (L v)).adj_iff.1
      ((multigraphOfPairList (L v)).toSimpleGraph_adj.1 hab)).2
    rw [multigraphOfPairList_ends] at hk
    let h_in : H := ⟨v, k, false⟩
    have hex_j : ∃ j : Fin p, β (cyc j) = h_in ∨ β (cyc j) = α h_in := by
      rcases hp_cover h_in with ⟨j, hj⟩ | ⟨j, hj⟩
      · refine ⟨prevIdx j, Or.inr ?_⟩
        have hstep : cyc j = α (β (cyc (prevIdx j))) := by
          have := hcyc_next (prevIdx j)
          rw [nextIdx_prevIdx] at this
          exact this
        have h1 : α (cyc j) = β (cyc (prevIdx j)) := by
          rw [hstep, hα_inv]
        rw [← h1]
        exact congrArg α hj.symm
      · exact ⟨j, Or.inl hj.symm⟩
    rcases hex_j with ⟨j, hj⟩
    let i : Fin w.length := Fin.cast hw_len.symm j
    have hi_cast : Fin.cast hw_len i = j := by ext; rfl
    have hi_vtx : w.getVert (nextIdx i).val = v := by
      rw [hcast_next i, hi_cast, hw_getVert (nextIdx j), hcyc_next j, hα_vtx]
      rcases hj with hj | hj
      · rw [hj]
      · rw [hj, hα_vtx]
    have hprev : w.getVert i.val = (nbr (β (cyc j))).1 := by
      have hcast : i.val = j.val := rfl
      rw [hcast, hw_getVert j]
      have hinv := hvtx_β_eq (β (cyc j))
      rw [hβ_inv] at hinv
      exact hinv
    have hnext2 : w.getVert (nextIdx (nextIdx i)).val = (nbr (α (β (cyc j)))).1 := by
      rw [hcast_next2 i, hi_cast, hw_getVert (nextIdx (nextIdx j)), hcyc_next (nextIdx j),
        hα_vtx, hvtx_β_eq, hcyc_next j]
    have h1adj : G.Adj v (w.getVert i.val) := by
      rw [← hi_vtx]; exact (adj_getVert_nextIdx w i).symm
    have h2adj : G.Adj v (w.getVert (nextIdx (nextIdx i)).val) := by
      rw [← hi_vtx]; exact adj_getVert_nextIdx w (nextIdx i)
    have hlink_ab : (junctionGraph w v).ends ⟨i, hi_vtx⟩ = s(a, b) := by
      rw [junctionGraph_ends w v i hi_vtx h1adj h2adj]
      rcases hj with hj | hj
      · have he1 : (⟨w.getVert i.val, h1adj⟩ : G.neighborSet v) = (L v)[k.val].1 := by
          apply Subtype.ext
          change w.getVert i.val = (L v)[k.val].1.1
          rw [hprev, hj]; rfl
        have he2 : (⟨w.getVert (nextIdx (nextIdx i)).val, h2adj⟩ : G.neighborSet v) =
            (L v)[k.val].2 := by
          apply Subtype.ext
          change w.getVert (nextIdx (nextIdx i)).val = (L v)[k.val].2.1
          rw [hnext2, hj]; rfl
        rw [he1, he2]
        exact hk
      · have he1 : (⟨w.getVert i.val, h1adj⟩ : G.neighborSet v) = (L v)[k.val].2 := by
          apply Subtype.ext
          change w.getVert i.val = (L v)[k.val].2.1
          rw [hprev, hj]; rfl
        have he2 : (⟨w.getVert (nextIdx (nextIdx i)).val, h2adj⟩ : G.neighborSet v) =
            (L v)[k.val].1 := by
          apply Subtype.ext
          change w.getVert (nextIdx (nextIdx i)).val = (L v)[k.val].1.1
          rw [hnext2, hj, hα_inv]; rfl
        rw [he1, he2, Sym2.eq_swap]
        exact hk
    rw [(junctionGraph w v).toSimpleGraph_adj, (junctionGraph w v).adj_iff]
    exact ⟨(multigraphOfPairList (L v)).toSimpleGraph.ne_of_adj hab, ⟨i, hi_vtx⟩, hlink_ab⟩
  let T : GraphThreading G :=
    { start := vtx (cyc ⟨0, hp_pos⟩)
      walk := w
      visits_all_edges := fun e he ↦ by
        have hpos : 0 < w.edges.count e := by
          have hcnt := hw_count e he
          rw [walkEdgeCount_eq] at hcnt
          rw [hcnt]
          rcases e with ⟨a, b⟩
          exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hx.c1 a b he)
        exact List.count_pos_iff.1 hpos
      no_uturns := hw_nouturn
      junction_connected := hw_jconn }
  refine ⟨T, hw_count, ?_, ?_⟩
  · rw [← T.localLength_walkEdgeCount G, localLength_eq, localLength_eq]
    exact Finset.sum_congr rfl fun e he ↦ hw_count e ((SimpleGraph.mem_edgeFinset).1 he)
  · intro ℓ
    rw [← T.weightedLocalLength_walkEdgeCount G ℓ, weightedLocalLength_eq, weightedLocalLength_eq]
    exact Finset.sum_congr rfl fun e he ↦ by
      rw [hw_count e ((SimpleGraph.mem_edgeFinset).1 he)]

/-- Full global-to-local equivalence (Theorem 2.2): a finite connected graph `G` with minimum
degree at least `2` admits a global graph threading with edge counts `x` iff `x` is a local
threading of `G`. -/
theorem exists_graphThreading_iff_isLocalThreading {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (x : Sym2 V → ℕ) :
    (∃ T : GraphThreading G, ∀ e ∈ G.edgeSet, walkEdgeCount T.walk e = x e) ↔
      IsLocalThreading G x := by
  constructor
  · rintro ⟨T, hT⟩
    have hloc := T.isLocalThreading G
    exact
      { c1 := fun u v huv ↦ hT s(u, v) huv ▸ hloc.c1 u v huv
        c2 := fun v ↦ by
          have hsum : ∑ u ∈ G.neighborFinset v, x s(u, v) =
              ∑ u ∈ G.neighborFinset v, walkEdgeCount T.walk s(u, v) :=
            Finset.sum_congr rfl fun u hu ↦
              (hT s(u, v) ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm).symm
          rw [hsum]; exact hloc.c2 v
        c3 := fun u v huv ↦ by
          have hsum : ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) =
              ∑ w ∈ (G.neighborFinset v).erase u, walkEdgeCount T.walk s(w, v) :=
            Finset.sum_congr rfl fun w hw ↦
              (hT s(w, v)
                ((SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_of_mem_erase hw)).symm).symm
          rw [hsum, ← hT s(u, v) huv]
          exact hloc.c3 u v huv
        c4 := fun v ↦ by
          have hsum : ∑ u ∈ G.neighborFinset v, x s(u, v) =
              ∑ u ∈ G.neighborFinset v, walkEdgeCount T.walk s(u, v) :=
            Finset.sum_congr rfl fun u hu ↦
              (hT s(u, v) ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm).symm
          rw [hsum]; exact hloc.c4 v }
  · intro hx
    obtain ⟨T, hT, _, _⟩ := exists_graphThreading_of_isLocalThreading G hconn hmin x hx
    exact ⟨T, hT⟩

/-- Equivalence of unweighted optimality between global graph threadings and local threadings. -/
theorem isOptimalThreading_iff_isOptimalLocalThreading {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (T : GraphThreading G) :
    IsOptimalThreading G T ↔ IsOptimalLocalThreading G (walkEdgeCount T.walk) := by
  rw [isOptimalThreading_iff, isOptimalLocalThreading_iff]
  constructor
  · intro hopt
    refine ⟨T.isLocalThreading G, fun y hy ↦ ?_⟩
    obtain ⟨T', _, hlen', _⟩ := exists_graphThreading_of_isLocalThreading G hconn hmin y hy
    rw [T.localLength_walkEdgeCount G, ← hlen']
    exact hopt T'
  · rintro ⟨_, hopt⟩ T'
    rw [← T.localLength_walkEdgeCount G, ← T'.localLength_walkEdgeCount G]
    exact hopt (walkEdgeCount T'.walk) (T'.isLocalThreading G)

/-- Equivalence of weighted optimality between global graph threadings and local threadings. -/
theorem isWeightedOptimalThreading_iff_isWeightedOptimalLocalThreading
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ℓ : Sym2 V → ℝ) (T : GraphThreading G) :
    IsWeightedOptimalThreading G ℓ T ↔
      IsWeightedOptimalLocalThreading G ℓ (walkEdgeCount T.walk) := by
  rw [isWeightedOptimalThreading_iff, isWeightedOptimalLocalThreading_iff]
  constructor
  · intro hopt
    refine ⟨T.isLocalThreading G, fun y hy ↦ ?_⟩
    obtain ⟨T', _, _, hlen'⟩ := exists_graphThreading_of_isLocalThreading G hconn hmin y hy
    rw [T.weightedLocalLength_walkEdgeCount G ℓ, ← hlen' ℓ]
    exact hopt T'
  · rintro ⟨_, hopt⟩ T'
    rw [← T.weightedLocalLength_walkEdgeCount G ℓ, ← T'.weightedLocalLength_walkEdgeCount G ℓ]
    exact hopt (walkEdgeCount T'.walk) (T'.isLocalThreading G)

end AlternatingEulerian

end Papers.arxiv_2309_10122
