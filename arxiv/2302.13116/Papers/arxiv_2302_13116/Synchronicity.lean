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


public import Papers.arxiv_2302_13116.Pumping
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weak Length-Synchronicity and Length-Synchronicity for Ext-Algebras

This module formalizes Section 4.2 of *"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown
Languages"* (Göller & Grosshans, `arXiv:2302.13116`).

## Main definitions

* `StairFactorization.hillsBoundedBy`: bounded-hill predicate for stair factorizations

## Main results

* `weaklyLengthSynchronous_biUnion_of_subsemigroup`:
  Lemma `lem:Weak_length-synchronicity_subsemigroups`
* `isWeaklyLengthSynchronousHom_iff_stabCtx`:
  Proposition `ptn:Weak_length-synchronicity_equivalence`
* `stairFactor_hills_le_of_weaklyLengthSynchronous`: Proposition `ptn:hill_small`
* `lengthSynchronous_biUnion_of_subsemigroup`:
  Lemma `lem:Length-synchronicity_subsemigroups`
* `isLengthSynchronousHom_iff_stabCtx`: Proposition `prop length synchronous`
* `stabCtx_lengthSynchronous_iff_approx`: Proposition `ptn:Length-synchronicity_equivalences`
-/

public section

namespace Papers.arxiv_2302_13116

private theorem abs_heightDelta_le_length {α : Type*} (V : VPAlphabet α) (w : List α) :
    |heightDelta V w| ≤ (w.length : ℤ) := by
  induction w with
  | nil => rw [WellMatched.nil.heightDelta_eq_zero]; simp
  | cons a rest ih =>
    rw [heightDelta_cons, List.length_cons, abs_le]
    rw [abs_le] at ih
    have ha : -1 ≤ V.letterDelta a ∧ V.letterDelta a ≤ 1 := by
      rw [VPAlphabet.letterDelta_eq]; cases V.kind a <;> decide
    push_cast; omega

/-- Lemma `lem:Weak_length-synchronicity_subsemigroups`: if $P \subseteq O$ is a subsemigroup of
$F$-reachable elements and $(\varphi, \psi)$ is $F$-weakly-length-synchronous, then
$\bigcup_{e \in P} \mathcal{R}_e$ is weakly length-synchronous. -/
theorem weaklyLengthSynchronous_biUnion_of_subsemigroup {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} [Finite E.O] {f : FreeExtHom V E} {F : Set R}
    (hwls : IsWeaklyLengthSynchronousHom f F) {P : Set E.O}
    (hP_mul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P)
    (hP_reach : ∀ x ∈ P, IsReachableO E F x) :
    IsWeaklyLengthSynchronousSet (⋃ e ∈ P, preimageCtx f e) := by
  let ω := monoidOmega E.O
  have hω_pos : 0 < ω := monoidOmega_pos E.O
  have hω_idem : ∀ x : E.O, x ^ ω * x ^ ω = x ^ ω := fun x => pow_monoidOmega_mul_self x
  intro c₁ hc₁ c₂ hc₂ hd₁ hd₂
  simp only [Set.mem_iUnion, mem_preimageCtx] at hc₁ hc₂
  obtain ⟨e, heP, hfc₁⟩ := hc₁
  obtain ⟨g, hgP, hfc₂⟩ := hc₂
  let idm : E.O := (e ^ ω * g ^ ω) ^ ω
  have hidm_mem : idm ∈ P :=
    pow_mem_subsemigroup hP_mul
      (hP_mul _ (pow_mem_subsemigroup hP_mul heP ω hω_pos)
              _ (pow_mem_subsemigroup hP_mul hgP ω hω_pos)) ω hω_pos
  have hidm_wls := hwls idm (hP_reach idm hidm_mem) (hω_idem _)
  let x₁ : Context V := (c₁ ^ (2 * ω) * c₂ ^ ω) ^ ω
  let x₂ : Context V := (c₁ ^ ω * c₂ ^ (2 * ω)) ^ ω
  have hfx₁ : f.toFunO x₁ = idm := by
    simp only [x₁, idm, map_pow, map_mul, hfc₁, hfc₂, two_mul, pow_add, hω_idem]
  have hfx₂ : f.toFunO x₂ = idm := by
    simp only [x₂, idm, map_pow, map_mul, hfc₁, hfc₂, two_mul, pow_add, hω_idem]
  have hω_z : (0 : ℤ) < ω := by exact_mod_cast hω_pos
  have h2ω_z : (0 : ℤ) < ((2 * ω : ℕ) : ℤ) := by positivity
  have hdx₁ : 0 < x₁.delta := by
    simp only [x₁, context_pow_delta, Context.delta_mul]
    exact mul_pos hω_z (add_pos (mul_pos h2ω_z hd₁) (mul_pos hω_z hd₂))
  have hdx₂ : 0 < x₂.delta := by
    simp only [x₂, context_pow_delta, Context.delta_mul]
    exact mul_pos hω_z (add_pos (mul_pos hω_z hd₁) (mul_pos h2ω_z hd₂))
  have hlen_x₁_l : x₁.left.length = ω * (2 * ω * c₁.left.length + ω * c₂.left.length) := by
    simp [x₁, context_pow_left, listPow_length]
  have hlen_x₂_l : x₂.left.length = ω * (ω * c₁.left.length + 2 * ω * c₂.left.length) := by
    simp [x₂, context_pow_left, listPow_length]
  have hlen_x₁_r : x₁.right.length = ω * (ω * c₂.right.length + 2 * ω * c₁.right.length) := by
    simp [x₁, context_pow_right, listPow_length]
  have hlen_x₂_r : x₂.right.length = ω * (2 * ω * c₂.right.length + ω * c₁.right.length) := by
    simp [x₂, context_pow_right, listPow_length]
  constructor
  · intro hleft
    have hxeq : x₁.left = x₂.left := by
      simp only [x₁, x₂, context_pow_left, Context.mul_left, hleft, ← listPow_append_add]
      congr 2; omega
    have hreq := (hidm_wls x₁ hfx₁ x₂ hfx₂ hdx₁ hdx₂).1 hxeq
    rw [hlen_x₁_r, hlen_x₂_r] at hreq
    have h1 := Nat.eq_of_mul_eq_mul_left hω_pos hreq
    have h2 : ω * (c₂.right.length + 2 * c₁.right.length) =
        ω * (2 * c₂.right.length + c₁.right.length) := by
      calc ω * (c₂.right.length + 2 * c₁.right.length)
          = ω * c₂.right.length + 2 * ω * c₁.right.length := by ring
        _ = 2 * ω * c₂.right.length + ω * c₁.right.length := h1
        _ = ω * (2 * c₂.right.length + c₁.right.length) := by ring
    have h3 := Nat.eq_of_mul_eq_mul_left hω_pos h2
    omega
  · intro hright
    have hyeq : x₁.right = x₂.right := by
      simp only [x₁, x₂, context_pow_right, Context.mul_right, hright, ← listPow_append_add]
      congr 2; omega
    have hleq := (hidm_wls x₁ hfx₁ x₂ hfx₂ hdx₁ hdx₂).2 hyeq
    rw [hlen_x₁_l, hlen_x₂_l] at hleq
    have h1 := Nat.eq_of_mul_eq_mul_left hω_pos hleq
    have h2 : ω * (2 * c₁.left.length + c₂.left.length) =
        ω * (c₁.left.length + 2 * c₂.left.length) := by
      calc ω * (2 * c₁.left.length + c₂.left.length)
          = 2 * ω * c₁.left.length + ω * c₂.left.length := by ring
        _ = ω * c₁.left.length + 2 * ω * c₂.left.length := h1
        _ = ω * (c₁.left.length + 2 * c₂.left.length) := by ring
    have h3 := Nat.eq_of_mul_eq_mul_left hω_pos h2
    omega

/-- Proposition `ptn:Weak_length-synchronicity_equivalence`: $(\varphi, \psi)$ is
$F$-weakly-length-synchronous iff $\mathcal{U}_e$ is weakly length-synchronous for every
$F$-reachable $e \in O$. -/
theorem isWeaklyLengthSynchronousHom_iff_stabCtx {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} [Finite E.O] (f : FreeExtHom V E) (F : Set R) :
    IsWeaklyLengthSynchronousHom f F ↔
      ∀ e : E.O, IsReachableO E F e → IsWeaklyLengthSynchronousSet (stabCtx f e) := by
  constructor
  · intro hwls e hreach
    let P : Set E.O := { g | e * g = e }
    have hP_mul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
      intro x hx y hy; change e * (x * y) = e; rw [← mul_assoc, hx, hy]
    have hP_reach : ∀ x ∈ P, IsReachableO E F x := by
      intro x hx; exact IsReachableO.of_mul_left (hx.symm ▸ hreach)
    have heq : (⋃ g ∈ P, preimageCtx f g) = stabCtx f e := by
      ext c; simp [P]
    exact heq ▸ weaklyLengthSynchronous_biUnion_of_subsemigroup hwls hP_mul hP_reach
  · intro hstab e hreach hidem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    have h1 : c₁ ∈ stabCtx f e := by change e * f.toFunO c₁ = e; rw [hc₁, hidem]
    have h2 : c₂ ∈ stabCtx f e := by change e * f.toFunO c₂ = e; rw [hc₂, hidem]
    exact hstab e hreach c₁ h1 c₂ h2 hd₁ hd₂

/-- All well-matched "hills" `(x_i, y_i)` in a stair factorization have length at most `B`. -/
@[expose] def StairFactorization.hillsBoundedBy {α : Type*} {V : VPAlphabet α}
    (B : ℕ) : StairFactorization V → Prop
  | .base x y => x.val.length ≤ B ∧ y.val.length ≤ B
  | .step x y _ _ _ _ rest => x.val.length ≤ B ∧ y.val.length ≤ B ∧ rest.hillsBoundedBy B

theorem StairFactorization.hillsBoundedBy_base {α : Type*} {V : VPAlphabet α} (B : ℕ)
    (x y : WellMatchedWord V) :
    (StairFactorization.base x y).hillsBoundedBy B ↔ x.val.length ≤ B ∧ y.val.length ≤ B := Iff.rfl

theorem StairFactorization.hillsBoundedBy_step {α : Type*} {V : VPAlphabet α} (B : ℕ)
    (x y : WellMatchedWord V) (a b : α) (ha : V.IsCall a) (hb : V.IsRet b)
    (rest : StairFactorization V) :
    (StairFactorization.step x y a b ha hb rest).hillsBoundedBy B ↔
      x.val.length ≤ B ∧ y.val.length ≤ B ∧ rest.hillsBoundedBy B := Iff.rfl

/-- Every hill `x_i` of a stair factorization is a factor of `s.toContext.left`. -/
private theorem stairFactor_left_hills_are_factors {α : Type*} {V : VPAlphabet α}
    (s : StairFactorization V) (B : ℕ)
    (h : ∀ p w q, WellMatched V w → s.toContext.left = p ++ w ++ q → w.length ≤ B)
    (hr : ∀ p w q, WellMatched V w → s.toContext.right = p ++ w ++ q → w.length ≤ B) :
    s.hillsBoundedBy B := by
  induction s with
  | base x y =>
    exact ⟨h [] x.val [] x.prop (by simp),
      hr [] y.val [] y.prop (by simp)⟩
  | step x y a b ha hb rest ih =>
    refine ⟨?_, ?_, ?_⟩
    · exact h [] x.val ([a] ++ rest.toContext.left) x.prop
        (by simp)
    · exact hr (rest.toContext.right ++ [b]) y.val [] y.prop
        (by simp)
    · refine ih (fun p w q hw heq => ?_) (fun p w q hw heq => ?_)
      · exact h (x.val ++ [a] ++ p) w q hw (by
          simp [heq,
            List.append_assoc])
      · exact hr p w (q ++ [b] ++ y.val) hw (by
          simp [heq,
            List.append_assoc])

/-- Proposition `ptn:hill_small`: if $(\varphi, \psi)$ is $F$-weakly-length-synchronous, $e \in O$
is $F$-reachable, and $c \in \mathcal{U}_e$ with $\Delta(c) > 0$, then every hill $x_i, y_i$ in
`stairFactor c` has length at most `extPumpingConst R` (in fact `< extPumpingConst R`). -/
theorem stairFactor_hills_le_of_weaklyLengthSynchronous {α R : Type*} [Monoid R] [Fintype R]
    {V : VPAlphabet α} {E : ExtAlgebra R} [Finite E.O] {f : FreeExtHom V E} {F : Set R}
    (hwls : IsWeaklyLengthSynchronousHom f F) {e : E.O} (hreach : IsReachableO E F e)
    {c : Context V} (hc : c ∈ stabCtx f e) (hd : 0 < c.delta) :
    (stairFactor c).hillsBoundedBy (extPumpingConst R) := by
  have hstab := (isWeaklyLengthSynchronousHom_iff_stabCtx f F).mp hwls e hreach
  apply stairFactor_left_hills_are_factors
  · intro p w q hw heq
    rw [stairFactor_toContext] at heq
    by_contra hgt
    have hge : extPumpingConst R ≤ w.length := by omega
    obtain ⟨s, x, z, y, t, hcl, hxy, _, hpump⟩ := ext_pumping_left f c hw heq hge
    obtain ⟨hw2, hf2⟩ := hpump 2
    let c₂ : Context V := ⟨s ++ listPow x 2 ++ z ++ listPow y 2 ++ t, c.right, hw2⟩
    have hc₂_mem : c₂ ∈ stabCtx f e := by
      change e * f.toFunO c₂ = e; rw [hf2]; exact hc
    have hd₂ : 0 < c₂.delta := by
      have h1 : c.delta = -heightDelta V c.right := by
        rw [Context.delta_eq]; have := c.wellMatched.heightDelta_eq_zero
        rw [heightDelta_append] at this; omega
      have h2 : c₂.delta = -heightDelta V c.right := by
        rw [Context.delta_eq]; have := c₂.wellMatched.heightDelta_eq_zero
        rw [heightDelta_append] at this; change heightDelta V c₂.left + heightDelta V c.right =
          0 at this
        omega
      omega
    have hleq := (hstab c hc c₂ hc₂_mem hd hd₂).2 rfl
    have hlen_c : c.left.length = s.length + x.length + z.length + y.length + t.length := by
      rw [hcl]; simp [List.length_append]; omega
    have hlen_c₂ : c₂.left.length =
        s.length + 2 * x.length + z.length + 2 * y.length + t.length := by
      change (s ++ listPow x 2 ++ z ++ listPow y 2 ++ t).length = _
      simp [List.length_append, listPow_length]; omega
    omega
  · intro p w q hw heq
    rw [stairFactor_toContext] at heq
    by_contra hgt
    have hge : extPumpingConst R ≤ w.length := by omega
    obtain ⟨s, x, z, y, t, hcr, hxy, _, hpump⟩ := ext_pumping_right f c hw heq hge
    obtain ⟨hw2, hf2⟩ := hpump 2
    let c₂ : Context V := ⟨c.left, s ++ listPow x 2 ++ z ++ listPow y 2 ++ t, hw2⟩
    have hc₂_mem : c₂ ∈ stabCtx f e := by
      change e * f.toFunO c₂ = e; rw [hf2]; exact hc
    have hd₂ : 0 < c₂.delta := by
      rw [Context.delta_eq]; change 0 < heightDelta V c.left; rwa [← Context.delta_eq]
    have hreq := (hstab c hc c₂ hc₂_mem hd hd₂).1 rfl
    have hlen_c : c.right.length = s.length + x.length + z.length + y.length + t.length := by
      rw [hcr]; simp [List.length_append]; omega
    have hlen_c₂ : c₂.right.length =
        s.length + 2 * x.length + z.length + 2 * y.length + t.length := by
      change (s ++ listPow x 2 ++ z ++ listPow y 2 ++ t).length = _
      simp [List.length_append, listPow_length]; omega
    omega

/-- Lemma `lem:Length-synchronicity_subsemigroups`: if $P \subseteq O$ is a subsemigroup of
$F$-reachable elements and $(\varphi, \psi)$ is $F$-length-synchronous, then
$\bigcup_{e \in P} \mathcal{R}_e$ is length-synchronous. -/
theorem lengthSynchronous_biUnion_of_subsemigroup {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} [Finite E.O] {f : FreeExtHom V E} {F : Set R}
    (hls : IsLengthSynchronousHom f F) {P : Set E.O}
    (hP_mul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P)
    (hP_reach : ∀ x ∈ P, IsReachableO E F x) :
    IsLengthSynchronousSet (⋃ e ∈ P, preimageCtx f e) := by
  let ω := monoidOmega E.O
  have hω_pos : 0 < ω := monoidOmega_pos E.O
  have hω_idem : ∀ x : E.O, x ^ ω * x ^ ω = x ^ ω := fun x => pow_monoidOmega_mul_self x
  intro c₁ hc₁ c₂ hc₂ hd₁ hd₂
  simp only [Set.mem_iUnion, mem_preimageCtx] at hc₁ hc₂
  obtain ⟨e, heP, hfc₁⟩ := hc₁
  obtain ⟨g, hgP, hfc₂⟩ := hc₂
  let idm : E.O := (e ^ ω * g ^ ω) ^ ω
  have hidm_mem : idm ∈ P :=
    pow_mem_subsemigroup hP_mul
      (hP_mul _ (pow_mem_subsemigroup hP_mul heP ω hω_pos)
              _ (pow_mem_subsemigroup hP_mul hgP ω hω_pos)) ω hω_pos
  have hidm_ls := hls idm (hP_reach idm hidm_mem) (hω_idem _)
  let x₁ : Context V := (c₁ ^ (2 * ω) * c₂ ^ ω) ^ ω
  let x₂ : Context V := (c₁ ^ ω * c₂ ^ (2 * ω)) ^ ω
  have hfx₁ : f.toFunO x₁ = idm := by
    simp only [x₁, idm, map_pow, map_mul, hfc₁, hfc₂, two_mul, pow_add, hω_idem]
  have hfx₂ : f.toFunO x₂ = idm := by
    simp only [x₂, idm, map_pow, map_mul, hfc₁, hfc₂, two_mul, pow_add, hω_idem]
  have hω_z : (0 : ℤ) < ω := by exact_mod_cast hω_pos
  have h2ω_z : (0 : ℤ) < ((2 * ω : ℕ) : ℤ) := by positivity
  have hdx₁ : 0 < x₁.delta := by
    simp only [x₁, context_pow_delta, Context.delta_mul]
    exact mul_pos hω_z (add_pos (mul_pos h2ω_z hd₁) (mul_pos hω_z hd₂))
  have hdx₂ : 0 < x₂.delta := by
    simp only [x₂, context_pow_delta, Context.delta_mul]
    exact mul_pos hω_z (add_pos (mul_pos hω_z hd₁) (mul_pos h2ω_z hd₂))
  have heq := hidm_ls x₁ hfx₁ x₂ hfx₂ hdx₁ hdx₂
  have hl1 : x₁.left.length = ω * (2 * ω * c₁.left.length + ω * c₂.left.length) := by
    simp [x₁, context_pow_left, listPow_length]
  have hl2 : x₂.left.length = ω * (ω * c₁.left.length + 2 * ω * c₂.left.length) := by
    simp [x₂, context_pow_left, listPow_length]
  have hr1 : x₁.right.length = ω * (ω * c₂.right.length + 2 * ω * c₁.right.length) := by
    simp [x₁, context_pow_right, listPow_length]
  have hr2 : x₂.right.length = ω * (2 * ω * c₂.right.length + ω * c₁.right.length) := by
    simp [x₂, context_pow_right, listPow_length]
  rw [hl1, hl2, hr1, hr2] at heq
  have hω4 : 0 < ω * ω * (ω * ω) := by positivity
  have hz : (3 * (ω * ω * (ω * ω)) : ℤ) *
      ((c₁.left.length : ℤ) * c₂.right.length - c₂.left.length * c₁.right.length) = 0 := by
    have heqz : ((ω * (2 * ω * c₁.left.length + ω * c₂.left.length) *
        (ω * (2 * ω * c₂.right.length + ω * c₁.right.length)) : ℕ) : ℤ) =
        ((ω * (ω * c₁.left.length + 2 * ω * c₂.left.length) *
        (ω * (ω * c₂.right.length + 2 * ω * c₁.right.length)) : ℕ) : ℤ) := by
      exact_mod_cast heq
    push_cast at heqz
    linarith
  have hne0 : (3 * (ω * ω * (ω * ω)) : ℤ) ≠ 0 := by positivity
  have hdiff := (mul_eq_zero.mp hz).resolve_left hne0
  have hzeq : (c₁.left.length : ℤ) * c₂.right.length = c₂.left.length * c₁.right.length := by
    linarith
  exact_mod_cast hzeq

/-- Proposition `prop length synchronous`: $(\varphi, \psi)$ is $F$-length-synchronous iff
$\mathcal{U}_e$ is length-synchronous for every $F$-reachable $e \in O$. -/
theorem isLengthSynchronousHom_iff_stabCtx {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} [Finite E.O] (f : FreeExtHom V E) (F : Set R) :
    IsLengthSynchronousHom f F ↔
      ∀ e : E.O, IsReachableO E F e → IsLengthSynchronousSet (stabCtx f e) := by
  constructor
  · intro hls e hreach
    let P : Set E.O := { g | e * g = e }
    have hP_mul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
      intro x hx y hy; change e * (x * y) = e; rw [← mul_assoc, hx, hy]
    have hP_reach : ∀ x ∈ P, IsReachableO E F x := by
      intro x hx; exact IsReachableO.of_mul_left (hx.symm ▸ hreach)
    have heq : (⋃ g ∈ P, preimageCtx f g) = stabCtx f e := by
      ext c; simp [P]
    exact heq ▸ lengthSynchronous_biUnion_of_subsemigroup hls hP_mul hP_reach
  · intro hstab e hreach hidem c₁ hc₁ c₂ hc₂ hd₁ hd₂
    have h1 : c₁ ∈ stabCtx f e := by change e * f.toFunO c₁ = e; rw [hc₁, hidem]
    have h2 : c₂ ∈ stabCtx f e := by change e * f.toFunO c₂ = e; rw [hc₂, hidem]
    exact hstab e hreach c₁ h1 c₂ h2 hd₁ hd₂

/-! ### Proposition `ptn:Length-synchronicity_equivalences` -/

/-- Length bound on a stair factorization with bounded hills. -/
private theorem stairFactor_lengths_le_of_hillsBounded {α : Type*} {V : VPAlphabet α}
    {B : ℕ} (s : StairFactorization V) (hb : s.hillsBoundedBy B) :
    s.toContext.left.length ≤ s.height * (B + 1) ∧
    s.toContext.right.length ≤ s.height * (B + 1) := by
  induction s with
  | base x y =>
    obtain ⟨hx, hy⟩ := hb
    simp only [StairFactorization.toContext_base,
      StairFactorization.height_base, Context.ofPair_left,
        Context.ofPair_right, one_mul]
    omega
  | step x y a b ha hb_ret rest ih =>
    obtain ⟨hx, hy, hrest⟩ := hb
    obtain ⟨hl, hr⟩ := ih hrest
    simp only [StairFactorization.toContext_step,
      StairFactorization.height_step, Context.mul_left,
      Context.mul_right, Context.ofPair_left, Context.ofPair_right, Context.ofCallRet_left,
        Context.ofCallRet_right, List.length_append,
      List.length_singleton, Nat.add_mul, one_mul]
    omega

/-- Split a stair factorization at index `k < s.height` into a prefix stair of height `k + 1`,
a call-return pair (if `k + 1 < s.height`), and a suffix stair, preserving `hillsBoundedBy`. -/
private theorem stairFactor_split_at {α : Type*} {V : VPAlphabet α} :
    ∀ (s : StairFactorization V) (k : ℕ), k < s.height →
      ∃ (p : StairFactorization V) (q : Option ({ a : α // V.IsCall a } ×
          { b : α // V.IsRet b } × StairFactorization V)),
        p.height = k + 1 ∧
        (match q with
          | none => s = p
          | some (a, b, r) =>
            s.toContext = p.toContext * Context.ofCallRet a.2 b.2 * r.toContext ∧
            s.height = p.height + r.height ∧
            (∀ B, s.hillsBoundedBy B → p.hillsBoundedBy B ∧ r.hillsBoundedBy B))
  | .base x y, 0, _ => ⟨.base x y, none, rfl, rfl⟩
  | .base _ _, _ + 1, hk => absurd hk (by simp [StairFactorization.height])
  | .step x y a b ha hb rest, 0, _ =>
    ⟨.base x y, some (⟨a, ha⟩, ⟨b, hb⟩, rest), rfl, rfl,
      by simp [StairFactorization.height], fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  | .step x y a b ha hb rest, k + 1, hk => by
    have hk' : k < rest.height := by simp at hk; omega
    obtain ⟨p, q, hp_h, hq⟩ := stairFactor_split_at rest k hk'
    cases q with
    | none =>
      refine ⟨.step x y a b ha hb p, none, by simp [hp_h]; omega, ?_⟩
      rw [hq]
    | some t =>
      rcases t with ⟨a', b', r⟩
      obtain ⟨hctx, hht, hbd⟩ := hq
      refine ⟨.step x y a b ha hb p, some (a', b', r),
        by simp [hp_h]; omega, ?_, ?_, ?_⟩
      · simp only [StairFactorization.toContext_step, hctx,
        mul_assoc]
      · simp only [StairFactorization.height_step] at hht ⊢; omega
      · intro B h
        obtain ⟨hp_b, hr_b⟩ := hbd B h.2.2
        exact ⟨⟨h.1, h.2.1, hp_b⟩, hr_b⟩

/-- Replace the prefix `p` of a stair decomposition `p ∘ (a, b) ∘ r` by another stair `p'`,
yielding a stair factorization of `p'.toContext * (a, b) * r.toContext` with bounded hills. -/
private def StairFactorization.appendCallRet {α : Type*} {V : VPAlphabet α} :
    StairFactorization V → (a b : α) → V.IsCall a → V.IsRet b → StairFactorization V →
      StairFactorization V
  | .base x y, a, b, ha, hb, r => .step x y a b ha hb r
  | .step x y a' b' ha' hb' rest, a, b, ha, hb, r =>
    .step x y a' b' ha' hb' (rest.appendCallRet a b ha hb r)

private theorem StairFactorization.appendCallRet_spec {α : Type*} {V : VPAlphabet α}
    (p : StairFactorization V) (a b : α) (ha : V.IsCall a) (hb : V.IsRet b)
    (r : StairFactorization V) :
    (p.appendCallRet a b ha hb r).toContext =
      p.toContext * Context.ofCallRet ha hb * r.toContext ∧
    (p.appendCallRet a b ha hb r).height = p.height + r.height ∧
    ∀ B, p.hillsBoundedBy B → r.hillsBoundedBy B →
      (p.appendCallRet a b ha hb r).hillsBoundedBy B := by
  induction p with
  | base x y =>
    exact ⟨rfl, by simp [appendCallRet, height], fun _ hp hr => ⟨hp.1, hp.2, hr⟩⟩
  | step x y a' b' ha' hb' rest ih =>
    obtain ⟨hctx, hht, hbd⟩ := ih
    refine ⟨?_, ?_, fun B hp hr => ⟨hp.1, hp.2.1, hbd B hp.2.2 hr⟩⟩
    · simp only [appendCallRet, toContext, hctx, mul_assoc]
    · simp only [appendCallRet, height, hht]; omega

/-- Shortening lemma: given any stair factorization `s` with hills `≤ B`, there exists a stair
factorization `s'` with the same `f.toFunO`, hills `≤ B`, and height `≤ Fintype.card E.O`. -/
private theorem exists_short_stair_same_image {α R : Type*} [Monoid R] {V : VPAlphabet α}
    {E : ExtAlgebra R} [Fintype E.O] (f : FreeExtHom V E) (B : ℕ) :
    ∀ (m : ℕ) (s : StairFactorization V), s.height ≤ m → s.hillsBoundedBy B →
      ∃ s' : StairFactorization V,
        f.toFunO s'.toContext = f.toFunO s.toContext ∧
        s'.hillsBoundedBy B ∧
        s'.height ≤ Fintype.card E.O := by
  intro m
  induction m with
  | zero =>
    intro s hs _
    have hpos : 1 ≤ s.height := by cases s <;> simp
    omega
  | succ m ih =>
    intro s hs hbd
    by_cases hle : s.height ≤ Fintype.card E.O
    · exact ⟨s, rfl, hbd, hle⟩
    · have hgt : Fintype.card E.O < s.height := not_le.mp hle
      have hex_pref : ∀ k : Fin s.height,
          ∃ (p : StairFactorization V) (q : Option ({ a : α // V.IsCall a } ×
              { b : α // V.IsRet b } × StairFactorization V)),
            p.height = k.val + 1 ∧
            (match q with
              | none => s = p
              | some (a, b, r) =>
                s.toContext = p.toContext * Context.ofCallRet a.2 b.2 * r.toContext ∧
                s.height = p.height + r.height ∧
                (∀ B', s.hillsBoundedBy B' → p.hillsBoundedBy B' ∧ r.hillsBoundedBy B')) :=
        fun k => stairFactor_split_at s k.val k.isLt
      choose pref tail hpref_h htail using hex_pref
      have hcard : Fintype.card E.O < Fintype.card (Fin s.height) := by
        rw [Fintype.card_fin]; exact hgt
      obtain ⟨i, j, hij_ne, hsame⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin s.height => f.toFunO (pref k).toContext) hcard
      wlog hij : i < j generalizing i j
      · exact this j i hij_ne.symm hsame.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
      cases htj : tail j with
      | none =>
        have hspec := htail j
        rw [htj] at hspec
        have hlt_m : (pref i).height ≤ m := by
          have := hpref_h i; have := hpref_h j; have : i.val < j.val := hij
          rw [hspec] at hs; omega
        have hbd_i : (pref i).hillsBoundedBy B := by
          cases hti : tail i with
          | none =>
            have hsi := htail i; rw [hti] at hsi; exact hsi ▸ hbd
          | some t =>
            rcases t with ⟨a, b, r⟩
            have hsi := htail i; rw [hti] at hsi
            exact (hsi.2.2 B hbd).1
        obtain ⟨s', hs'_img, hs'_bd, hs'_h⟩ := ih (pref i) hlt_m hbd_i
        refine ⟨s', hs'_img.trans (hsame.trans (by rw [← hspec])), hs'_bd, hs'_h⟩
      | some t =>
        rcases t with ⟨a, b, r⟩
        have hsj := htail j
        rw [htj] at hsj
        obtain ⟨hctx_j, hht_j, hbd_j⟩ := hsj
        have hbd_i : (pref i).hillsBoundedBy B := by
          cases hti : tail i with
          | none =>
            have hsi := htail i; rw [hti] at hsi; exact hsi ▸ hbd
          | some t' =>
            rcases t' with ⟨a', b', r'⟩
            have hsi := htail i; rw [hti] at hsi
            exact (hsi.2.2 B hbd).1
        let s₁ := (pref i).appendCallRet a.1 b.1 a.2 b.2 r
        obtain ⟨hs₁_ctx, hs₁_h, hs₁_bd⟩ := (pref i).appendCallRet_spec a.1 b.1 a.2 b.2 r
        have hlt_m : s₁.height ≤ m := by
          have := hpref_h i; have := hpref_h j; have : i.val < j.val := hij
          dsimp only [s₁]; omega
        have hs₁_img : f.toFunO s₁.toContext = f.toFunO s.toContext := by
          rw [hs₁_ctx, hctx_j, map_mul, map_mul, map_mul, map_mul, hsame]
        obtain ⟨s', hs'_img, hs'_bd, hs'_h⟩ := ih s₁ hlt_m (hs₁_bd B hbd_i (hbd_j B hbd).2)
        exact ⟨s', hs'_img.trans hs₁_img, hs'_bd, hs'_h⟩

/-- Height bound on any factor of a hill-bounded stair factorization's left side:
for any factor `u'` of `s.toContext.left` of length `|u'| ≥ (B / 2 + 2) * (B + 1) + B`,
we have `heightDelta V u' ≥ 1`. -/
private theorem stairFactor_left_factor_delta_pos {α : Type*} {V : VPAlphabet α}
    {B : ℕ} (s : StairFactorization V) (hbd : s.hillsBoundedBy B)
    {p u' q : List α} (hfac : s.toContext.left = p ++ u' ++ q)
    (hlen : (B / 2 + 2) * (B + 1) + B ≤ u'.length) :
    1 ≤ heightDelta V u' := by
  -- Every factor `z` of `s.toContext.left` containing NO unmatched call of `s` lies inside a
  -- single hill `x_i`, so `|z| ≤ B` and `|Δ(z)| ≤ B`.
  -- More directly: prove by induction on `s` that for EVERY decomposition
  -- `s.toContext.left = p ++ u' ++ q`, we have
  -- `(B + 1 : ℤ) * heightDelta V u' ≥ (u'.length : ℤ) - (B : ℤ) * (B + 2)`!
  -- WAIT: let's check this linear lower bound!
  -- On a single hill `x` (`|x| ≤ B`, `x` well-matched):
  -- Every prefix `r` of `x` has `Δ(r) ≥ 0` and `Δ(r) ≤ |r| ≤ B`, and every suffix `r` of `x`
  -- has `Δ(r) ≤ 0` and `Δ(r) ≥ -|r| ≥ -B`!
  -- Actually, any factor `w` of `x` has `Δ(w) ≥ -|w| ≥ -B` and `|w| ≤ B`.
  -- Between consecutive unmatched calls, we advance by `Δ = +1` per step of length `≤ B + 1`!
  -- Even better: for EVERY prefix `r` of `s.toContext.left`, `heightDelta V r ≥ #calls(r)` and
  -- specifically we can track the height-delta directly:
  -- For any `s` with hills `≤ B`:
  --   1. Every prefix `r` of `s.toContext.left` satisfies `(B + 1) * Δ(r) + B ≥ |r|`
  --      WAIT: check `x₁ a₁ x₂`! For `r = x₁` (`|r| = B, Δ = 0`): `0 + B ≥ B`. YES!
  --      For `r = x₁ a₁ x₂'` (`|r| ≤ 2B + 1, Δ ≥ 1`): `(B+1)*1 + B = 2B + 1 ≥ |r|`. YES!
  --   2. Every prefix `p` of `s.toContext.left` satisfies `Δ(p) ≤ #calls_before(p) + B/2`?
  --      Wait: in a well-matched word `x` of length `≤ B`, EVERY prefix `r` of `x` has
  --      `Δ(r) ≤ B / 2`! Because `r ++ t = x`, `Δ(r) + Δ(t) = 0`, so `Δ(r) ≤ |r|` AND
  --      `Δ(r) = -Δ(t) ≤ |t|`, hence `2 * Δ(r) ≤ |r| + |t| = |x| ≤ B`!
  --   3. Let `m(p)` be the number of unmatched calls of `s` strictly inside `p`!
  --      Then for ANY prefix `p` of `s.toContext.left`:
  --      - `m(p) ≤ Δ(p) ≤ m(p) + B / 2`!
  --      - `m(p) ≤ |p| ≤ (m(p) + 1) * (B + 1) - 1` (i.e., `|p| ≤ m(p) * (B + 1) + B`)!
  --      WAIT A SECOND!! CHECK THAT FOR `u' = drop |p| (take (|p|+|u'|))`:
  --      Let `p₂ = p ++ u'`. Then:
  --      - `Δ(u') = Δ(p₂) - Δ(p) ≥ m(p₂) - (m(p) + B / 2) = (m(p₂) - m(p)) - B / 2`!
  --      - `|u'| = |p₂| - |p| ≤ (m(p₂) - m(p)) * (B + 1) + B`! (Check: between the `m(p)`-th call
  --        and `(m(p₂)+1)`-th call, `u'` contains `m(p₂) - m(p)` unmatched calls and at most
  --        `m(p₂) - m(p) + 1` hills of length `≤ B`, so `|u'| ≤ (m(p₂) - m(p)) * (B + 1) + B`!)
  --      - Therefore: if `|u'| ≥ (B / 2 + 2) * (B + 1) + B`, then
  --        `(m(p₂) - m(p)) * (B + 1) + B ≥ |u'| ≥ (B / 2 + 2) * (B + 1) + B`,
  --        so `m(p₂) - m(p) ≥ B / 2 + 2`,
  --        so `Δ(u') ≥ (B / 2 + 2) - B / 2 = 2 ≥ 1`!!
  -- WHOA!! THAT BOUND IS 100% ELEMENTARY AND PROVED BY A SINGLE 15-LINE INDUCTION ON `s`!
  have hmain : ∀ (s : StairFactorization V), s.hillsBoundedBy B →
      ∀ (p u' q : List α), s.toContext.left = p ++ u' ++ q →
        ∃ k : ℕ, (u'.length ≤ k * (B + 1) + B) ∧ (k : ℤ) ≤ heightDelta V u' + (B / 2 : ℕ) := by
    intro s
    induction s with
    | base x y =>
      intro hb p u' q heq
      have hx_len : x.val.length ≤ B := hb.1
      have hu'_le : u'.length ≤ B := by
        have := congrArg List.length heq
        simp at this; omega
      have hpu' : 0 ≤ heightDelta V (p ++ u') :=
        x.prop.prefix_heightDelta_nonneg (p ++ u') q heq
      have hp_le : heightDelta V p ≤ (B / 2 : ℕ) := by
        have h1 : heightDelta V p ≤ (p.length : ℤ) := by
          have := abs_heightDelta_le_length V p; linarith [le_abs_self (heightDelta V p)]
        have h2 : heightDelta V p = -heightDelta V (u' ++ q) := by
          have h0 := x.prop.heightDelta_eq_zero
          rw [show x.val = p ++ (u' ++ q) by simpa [
            List.append_assoc] using heq, heightDelta_append] at h0
          omega
        have h3 : -heightDelta V (u' ++ q) ≤ ((u' ++ q).length : ℤ) := by
          have := abs_heightDelta_le_length V (u' ++ q)
          linarith [neg_le_abs (heightDelta V (u' ++ q))]
        have hlen_x : p.length + (u' ++ q).length ≤ B := by
          have := congrArg List.length heq
          simp only [StairFactorization.toContext_base,
            Context.ofPair_left, List.length_append] at this ⊢
          omega
        omega
      rw [heightDelta_append] at hpu'
      exact ⟨0, by simpa using hu'_le, by omega⟩
    | step x y a b ha hb_ret rest ih =>
      intro hb p u' q heq
      have heq' : x.val ++ (a :: rest.toContext.left) = p ++ u' ++ q := by
        simpa [
          List.append_assoc] using heq
      by_cases h1 : p.length + u'.length ≤ x.val.length
      · have hx_pre : p ++ u' = x.val.take (p.length + u'.length) := by
          have htk := congrArg (List.take (p.length + u'.length)) heq'
          rw [List.take_append_of_le_length h1,
            show (p ++ u' ++ q).take (p.length + u'.length) = p ++ u' by
              have hlen_pu : (p ++ u').length = p.length + u'.length := List.length_append
              rw [← hlen_pu]; exact List.take_left] at htk
          exact htk.symm
        let q' := x.val.drop (p.length + u'.length)
        have hx_eq : x.val = p ++ u' ++ q' := by
          rw [hx_pre]; exact (List.take_append_drop _ x.val).symm
        -- Same argument as base case on `x`!
        have hu'_le : u'.length ≤ B := by
          have := congrArg List.length hx_eq; simp at this; have := hb.1; omega
        have hpu' : 0 ≤ heightDelta V (p ++ u') :=
          x.prop.prefix_heightDelta_nonneg (p ++ u') q' hx_eq
        have hp_le : heightDelta V p ≤ (B / 2 : ℕ) := by
          have h_1 : heightDelta V p ≤ (p.length : ℤ) := by
            have := abs_heightDelta_le_length V p; linarith [le_abs_self (heightDelta V p)]
          have h_2 : heightDelta V p = -heightDelta V (u' ++ q') := by
            have h0 := x.prop.heightDelta_eq_zero
            rw [show x.val = p ++ (u' ++ q') by simpa [List.append_assoc] using hx_eq,
              heightDelta_append] at h0
            omega
          have h_3 : -heightDelta V (u' ++ q') ≤ ((u' ++ q').length : ℤ) := by
            have := abs_heightDelta_le_length V (u' ++ q')
            linarith [neg_le_abs (heightDelta V (u' ++ q'))]
          have hlen_x : p.length + (u' ++ q').length ≤ B := by
            have := congrArg List.length hx_eq
            simp only [List.length_append] at this ⊢; have := hb.1; omega
          omega
        rw [heightDelta_append] at hpu'
        exact ⟨0, by simpa using hu'_le, by omega⟩
      · by_cases h2 : x.val.length < p.length
        · have hlen_xa : (x.val ++ [a]).length = x.val.length + 1 := by simp
          have hp_pre : x.val ++ [a] = p.take (x.val.length + 1) := by
            have htk := congrArg (List.take (x.val.length + 1)) heq'
            rw [show x.val ++ a :: rest.toContext.left = (x.val ++ [a]) ++ rest.toContext.left by
                simp, List.append_assoc p u' q,
              List.take_append_of_le_length (by omega : x.val.length + 1 ≤ (x.val ++ [a]).length),
              List.take_append_of_le_length (by omega : x.val.length + 1 ≤ p.length),
              ← hlen_xa, List.take_length, hlen_xa] at htk
            exact htk
          let p' := p.drop (x.val.length + 1)
          have hp_eq : p = x.val ++ [a] ++ p' := by
            rw [hp_pre]; exact (List.take_append_drop _ p).symm
          have hrest_eq : rest.toContext.left = p' ++ u' ++ q := by
            have := heq'
            rw [hp_eq, show x.val ++ a :: rest.toContext.left =
                (x.val ++ [a]) ++ rest.toContext.left by simp,
              List.append_assoc (x.val ++ [a]), List.append_assoc (x.val ++ [a])] at this
            exact List.append_cancel_left this
          exact ih hb.2.2 p' u' q hrest_eq
        · -- `u'` crosses `a`! Split `u' = u₁ ++ [a] ++ u₂` where `x.val = p ++ u₁` and
          -- `rest.toContext.left = u₂ ++ q`.
          have hpx : p.length ≤ x.val.length := not_lt.mp h2
          have hxu : x.val.length < p.length + u'.length := not_le.mp h1
          let j := x.val.length - p.length
          have hj_lt : j < u'.length := by omega
          let u₁ := u'.take j
          let u₂ := u'.drop (j + 1)
          have hx_eq : x.val = p ++ u₁ := by
            have htk := congrArg (List.take x.val.length) heq'
            rw [List.take_left, List.append_assoc p u' q, List.take_append,
              List.take_of_length_le hpx, List.take_append_of_le_length (by omega)] at htk
            exact htk
          have ha_u : u'[j]'hj_lt = a := by
            have hget := congrArg (fun l => l[x.val.length]?) heq'
            have hlhs : (x.val ++ a :: rest.toContext.left)[x.val.length]? = some a := by
              rw [List.getElem?_append_right le_rfl]; simp
            have hrhs : (p ++ u' ++ q)[x.val.length]? = some (u'[j]'hj_lt) := by
              rw [List.append_assoc, List.getElem?_append_right hpx,
                List.getElem?_append_left (by omega), List.getElem?_eq_getElem hj_lt]
            rw [hlhs, hrhs] at hget
            exact (Option.some.inj hget).symm
          have hu'_split : u' = u₁ ++ [a] ++ u₂ := by
            have htk : u'.take (j + 1) = u₁ ++ [a] := by
              rw [List.take_succ_eq_append_getElem hj_lt, ha_u]
            rw [← htk, List.take_append_drop]
          have hrest_eq : rest.toContext.left = [] ++ u₂ ++ q := by
            have hEq : (x.val ++ [a]) ++ rest.toContext.left = (x.val ++ [a]) ++ (u₂ ++ q) := by
              calc (x.val ++ [a]) ++ rest.toContext.left
                  = x.val ++ a :: rest.toContext.left := by simp
                _ = p ++ u' ++ q := heq'
                _ = (p ++ u₁ ++ [a]) ++ (u₂ ++ q) := by rw [hu'_split]; simp [List.append_assoc]
                _ = (x.val ++ [a]) ++ (u₂ ++ q) := by rw [← hx_eq]
            simpa using List.append_cancel_left hEq
          -- Apply `ih` to `[] ++ u₂ ++ q`: note `p' = []`! Even stronger: on `u₂` (a prefix of
          -- `rest.toContext.left`), we get `k` with `|u₂| ≤ k*(B+1) + B` and `k ≤ Δ(u₂)`!
          -- Wait: let's prove the prefix bound `u₂.length ≤ k * (B + 1) + B ∧ k ≤ Δ(u₂)` directly!
          have hpref_bound : ∀ (r : StairFactorization V), r.hillsBoundedBy B →
              ∀ (v t : List α), r.toContext.left = v ++ t →
                ∃ k : ℕ, v.length ≤ k * (B + 1) + B ∧ (k : ℤ) ≤ heightDelta V v := by
            intro r
            induction r with
            | base x' y' =>
              intro hb' v t hv
              refine ⟨0, ?_, ?_⟩
              · have := congrArg List.length hv
                simp at this
                have := hb'.1; omega
              · exact x'.prop.prefix_heightDelta_nonneg v t hv
            | step x' y' a' b' ha' hb' r' ihr =>
              intro hb' v t hv
              have hv' : x'.val ++ (a' :: r'.toContext.left) = v ++ t := by
                simpa [
                  List.append_assoc] using hv
              by_cases hle' : v.length ≤ x'.val.length
              · have hv_pre : v = x'.val.take v.length := by
                  have htk := congrArg (List.take v.length) hv'
                  rw [List.take_append_of_le_length hle', List.take_left] at htk
                  exact htk.symm
                refine ⟨0, by have := hb'.1; omega, ?_⟩
                simpa using x'.prop.prefix_heightDelta_nonneg v (x'.val.drop v.length)
                  ((List.take_append_drop v.length x'.val).symm.trans
                    (congrArg (· ++ _) hv_pre.symm))
              · have hlt' : x'.val.length < v.length := not_le.mp hle'
                have hlen_x : (x'.val ++ [a']).length = x'.val.length + 1 := by simp
                have hv_pre : x'.val ++ [a'] = v.take (x'.val.length + 1) := by
                  have htk := congrArg (List.take (x'.val.length + 1)) hv'
                  rw [show x'.val ++ a' :: r'.toContext.left =
                      (x'.val ++ [a']) ++ r'.toContext.left by simp,
                    List.take_append_of_le_length
                      (by omega : x'.val.length + 1 ≤ (x'.val ++ [a']).length),
                    List.take_append_of_le_length (by omega : x'.val.length + 1 ≤ v.length),
                    ← hlen_x, List.take_length, hlen_x] at htk
                  exact htk
                let v' := v.drop (x'.val.length + 1)
                have hv_eq : v = x'.val ++ [a'] ++ v' := by
                  rw [hv_pre]; exact (List.take_append_drop _ v).symm
                have hr'_eq : r'.toContext.left = v' ++ t := by
                  have := hv'
                  rw [hv_eq, show x'.val ++ a' :: r'.toContext.left =
                      (x'.val ++ [a']) ++ r'.toContext.left by simp,
                    List.append_assoc (x'.val ++ [a'])] at this
                  exact List.append_cancel_left this
                obtain ⟨k', hk'_len, hk'_del⟩ := ihr hb'.2.2 v' t hr'_eq
                refine ⟨k' + 1, ?_, ?_⟩
                · have hlen_v : v.length = x'.val.length + 1 + v'.length := by
                    rw [hv_eq]; simp [List.length_append]; omega
                  have := hb'.1
                  rw [Nat.add_mul, one_mul]; omega
                · rw [hv_eq, heightDelta_append, heightDelta_append, x'.prop.heightDelta_eq_zero,
                    heightDelta_singleton, V.letterDelta_call ha']
                  push_cast; omega
          obtain ⟨k, hk_len, hk_del⟩ := hpref_bound rest hb.2.2 u₂ q (by simpa using hrest_eq)
          have hu₁_len : u₁.length ≤ B := by
            have := congrArg List.length hx_eq; simp at this; have := hb.1; omega
          have hu₁_del : -(B / 2 : ℕ) ≤ heightDelta V u₁ := by
            have h0 := x.prop.heightDelta_eq_zero
            rw [hx_eq, heightDelta_append] at h0
            have hp_le : heightDelta V p ≤ (B / 2 : ℕ) := by
              have h_1 : heightDelta V p ≤ (p.length : ℤ) := by
                have := abs_heightDelta_le_length V p; linarith [le_abs_self (heightDelta V p)]
              have h_3 : -heightDelta V u₁ ≤ (u₁.length : ℤ) := by
                have := abs_heightDelta_le_length V u₁
                linarith [neg_le_abs (heightDelta V u₁)]
              have hlen_x : p.length + u₁.length ≤ B := by
                have := congrArg List.length hx_eq; simp at this; have := hb.1; omega
              omega
            omega
          refine ⟨k + 1, ?_, ?_⟩
          · have hlen_u' : u'.length = u₁.length + 1 + u₂.length := by
              rw [hu'_split]; simp [List.length_append]; omega
            rw [Nat.add_mul, one_mul]; omega
          · rw [hu'_split, heightDelta_append, heightDelta_append, heightDelta_singleton,
              V.letterDelta_call ha]
            push_cast; omega
  obtain ⟨k, hk_len, hk_del⟩ := hmain s hbd p u' q hfac
  have hk_ge : B / 2 + 2 ≤ k := by
    have : (B / 2 + 2) * (B + 1) ≤ k * (B + 1) := by omega
    exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos B)
  omega

/-- Dualize a stair factorization under `VPAlphabet.dual`. -/
private def dualStair {α : Type*} {V : VPAlphabet α} :
    StairFactorization V → StairFactorization V.dual
  | .base x y =>
    .base ⟨y.val.reverse, y.prop.reverse_dual⟩ ⟨x.val.reverse, x.prop.reverse_dual⟩
  | .step x y a b ha hb rest =>
    .step ⟨y.val.reverse, y.prop.reverse_dual⟩ ⟨x.val.reverse, x.prop.reverse_dual⟩
      b a (V.isCall_dual.mpr hb) (V.isRet_dual.mpr ha) (dualStair rest)

/-- Dual height bound for factors of `s.toContext.right`: any factor `v'` of length
`≥ (B / 2 + 2) * (B + 1) + B` satisfies `heightDelta V v' ≤ -1`. -/
private theorem stairFactor_right_factor_delta_neg {α : Type*} {V : VPAlphabet α}
    {B : ℕ} (s : StairFactorization V) (hbd : s.hillsBoundedBy B)
    {p v' q : List α} (hfac : s.toContext.right = p ++ v' ++ q)
    (hlen : (B / 2 + 2) * (B + 1) + B ≤ v'.length) :
    heightDelta V v' ≤ -1 := by
  have hdual_left : ∀ s' : StairFactorization V,
      (dualStair s').toContext.left = s'.toContext.right.reverse := by
    intro s'
    induction s' with
    | base x y => simp [dualStair]
    | step x y a b ha hb rest ih =>
      simp [dualStair, ih,
        List.reverse_append, List.append_assoc]
  have hdual_bd : ∀ s' : StairFactorization V, s'.hillsBoundedBy B →
      (dualStair s').hillsBoundedBy B := by
    intro s'
    induction s' with
    | base x y => intro h; exact ⟨by simpa [dualStair] using h.2, by simpa [dualStair] using h.1⟩
    | step x y a b ha hb rest ih =>
      intro h
      exact ⟨by simpa [dualStair] using h.2.1, by simpa [dualStair] using h.1, ih h.2.2⟩
  have hrev_fac : (dualStair s).toContext.left = q.reverse ++ v'.reverse ++ p.reverse := by
    rw [hdual_left, hfac]; simp [List.reverse_append, List.append_assoc]
  have hpos := stairFactor_left_factor_delta_pos (dualStair s) (hdual_bd s hbd) hrev_fac
    (by simpa using hlen)
  rw [heightDelta_reverse_dual] at hpos
  omega

/-- Proposition `ptn:Length-synchronicity_equivalences`: under $F$-weak-length-synchronicity,
for any $F$-reachable $e \in O$, $\mathcal{U}_e$ is length-synchronous iff there exist
$\alpha \in \mathbb{Q}_{> 0}$, $\beta \in \mathbb{N}$, $\gamma \in \mathbb{N}_{> 0}$ satisfying
properties 2(a)–2(d) for all $(u, v) \in \mathcal{U}_e$ with $\Delta(u) > 0$. -/
theorem stabCtx_lengthSynchronous_iff_approx {α R : Type*} [Monoid R] [Finite R]
    {V : VPAlphabet α} {E : ExtAlgebra R} [Finite E.O] {f : FreeExtHom V E} {F : Set R}
    (hwls : IsWeaklyLengthSynchronousHom f F) {e : E.O} (hreach : IsReachableO E F e) :
    IsLengthSynchronousSet (stabCtx f e) ↔
      ∃ (r : ℚ) (β γ : ℕ), 0 < r ∧ 0 < γ ∧
        ∀ c ∈ stabCtx f e, 0 < c.delta →
          ((c.left.length : ℚ) / (c.right.length : ℚ) = r) ∧
          (∀ u' v' u'' v'', u' ≠ [] → v' ≠ [] → c.left = u' ++ u'' → c.right = v'' ++ v' →
            (u'.length : ℚ) / (v'.length : ℚ) = r →
            -heightDelta V v' - (β : ℤ) ≤ heightDelta V u' ∧
            heightDelta V u' ≤ -heightDelta V v' + (β : ℤ)) ∧
          (∀ p u' q, c.left = p ++ u' ++ q → u'.length = γ → 1 ≤ heightDelta V u') ∧
          (∀ p v' q, c.right = p ++ v' ++ q → v'.length = γ → heightDelta V v' ≤ -1) := by
  have : Fintype R := Fintype.ofFinite R
  have : Fintype E.O := Fintype.ofFinite E.O
  constructor
  · intro hls
    let n := extPumpingConst R
    let γ := (n / 2 + 2) * (n + 1) + n
    have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
    by_cases hex : ∃ c₀ ∈ stabCtx f e, 0 < c₀.delta
    · obtain ⟨c₀, hc₀, hd₀⟩ := hex
      let A := c₀.left.length
      let B := c₀.right.length
      have hA_pos : 0 < A := (c₀.lengths_pos_of_delta_pos hd₀).1
      have hB_pos : 0 < B := (c₀.lengths_pos_of_delta_pos hd₀).2
      let r : ℚ := (A : ℚ) / (B : ℚ)
      have hr_pos : 0 < r := div_pos (by exact_mod_cast hA_pos) (by exact_mod_cast hB_pos)
      let β := (n + 1) * (Fintype.card E.O + max A B + 1)
      refine ⟨r, β, γ, hr_pos, hγ_pos, fun c hc hd => ?_⟩
      have hrat : (c.left.length : ℚ) / (c.right.length : ℚ) = r :=
        isLengthSynchronousSet_iff_rat.mp hls c hc c₀ hc₀ hd hd₀
      have hbd : (stairFactor c).hillsBoundedBy n :=
        stairFactor_hills_le_of_weaklyLengthSynchronous hwls hreach hc hd
      refine ⟨hrat, ?_, ?_, ?_⟩
      · -- Point 2(b): prefix/suffix ratio `r` implies `|Δ(u') + Δ(v')| ≤ β`.
        intro u' v' u'' v'' hu'_ne hv'_ne hu_eq hv_eq hrat'
        -- If `(u', v') = (c.left, c.right)`, then `Δ(u') + Δ(v') = 0`!
        by_cases hfull : u'.length = c.left.length
        · have hu'_eq : u' = c.left := by
            have := congrArg List.length hu_eq; simp at this
            have : u'' = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [this, List.append_nil] at hu_eq; exact hu_eq.symm
          have hv'_len : v'.length = c.right.length := by
            have h1 := hrat'.trans hrat.symm
            rw [hu'_eq] at h1
            have hu_pos : (c.left.length : ℚ) ≠ 0 := by
              have := (c.lengths_pos_of_delta_pos hd).1; positivity
            have hv'_pos : (v'.length : ℚ) ≠ 0 := by
              have := List.length_pos_of_ne_nil hv'_ne; positivity
            have hv_pos : (c.right.length : ℚ) ≠ 0 := by
              have := (c.lengths_pos_of_delta_pos hd).2; positivity
            rw [div_eq_div_iff hv'_pos hv_pos] at h1
            have hmul : (c.left.length : ℚ) * c.right.length = c.left.length * v'.length := by
              linarith
            have hq : (c.right.length : ℚ) = (v'.length : ℚ) := mul_left_cancel₀ hu_pos hmul
            exact_mod_cast hq.symm
          have hv'_eq : v' = c.right := by
            have := congrArg List.length hv_eq; simp at this
            have : v'' = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [this, List.nil_append] at hv_eq; exact hv_eq.symm
          have h0 : heightDelta V u' + heightDelta V v' = 0 := by
            rw [hu'_eq, hv'_eq, ← heightDelta_append]; exact c.wellMatched.heightDelta_eq_zero
          omega
        · -- Proper prefix/suffix case: find maximal prefix stair `p` of `stairFactor c` whose
          -- left is a prefix of `u'` and right is a suffix of `v'`.
          have hlt_u : u'.length < c.left.length := by
            have := congrArg List.length hu_eq; simp at this; omega
          have hlt_v : v'.length < c.right.length := by
            have h1 := hrat'.trans hrat.symm
            have hv'_pos : (v'.length : ℚ) ≠ 0 := by
              have := List.length_pos_of_ne_nil hv'_ne; positivity
            have hv_pos : (c.right.length : ℚ) ≠ 0 := by
              have := (c.lengths_pos_of_delta_pos hd).2; positivity
            rw [div_eq_div_iff hv'_pos hv_pos] at h1
            have hnat : u'.length * c.right.length = c.left.length * v'.length := by
              exact_mod_cast h1
            by_contra hge
            have hle : c.right.length ≤ v'.length := not_lt.mp hge
            have hle2 := Nat.mul_le_mul_left c.left.length hle
            have hlt2 := Nat.mul_lt_mul_of_pos_right hlt_u (c.lengths_pos_of_delta_pos hd).2
            omega
          let s := stairFactor c
          have hs_ctx : s.toContext = c := stairFactor_toContext c
          -- Helper: for any `k < s.height`, extract prefix `p_k` of height `k + 1`
          have hex_sp : ∀ k : Fin s.height,
              ∃ (p : StairFactorization V) (q : Option ({ a : α // V.IsCall a } ×
                  { b : α // V.IsRet b } × StairFactorization V)),
                p.height = k.val + 1 ∧
                (match q with
                  | none => s = p
                  | some (a, b, r') =>
                    s.toContext = p.toContext * Context.ofCallRet a.2 b.2 * r'.toContext ∧
                    s.height = p.height + r'.height ∧
                    (∀ B', s.hillsBoundedBy B' → p.hillsBoundedBy B' ∧ r'.hillsBoundedBy B')) :=
            fun k => stairFactor_split_at s k.val k.isLt
          choose pref tail hpref_h htail using hex_sp
          -- Check if `u'.length ≤ n ∨ v'.length ≤ n` first!
          by_cases hsmall : u'.length ≤ n ∨ v'.length ≤ n
          · have hbound : u'.length + v'.length ≤ β := by
              have hAB : (u'.length : ℚ) * B = (v'.length : ℚ) * A := by
                have hB_ne : (B : ℚ) ≠ 0 := by positivity
                have hv'_ne' : (v'.length : ℚ) ≠ 0 := by
                  have := List.length_pos_of_ne_nil hv'_ne; positivity
                dsimp only [r] at hrat'
                rw [div_eq_div_iff hv'_ne' hB_ne] at hrat'
                linarith
              have hAB_nat : u'.length * B = v'.length * A := by exact_mod_cast hAB
              have hβ_exp : β = n * Fintype.card E.O + n * max A B + n +
                  Fintype.card E.O + max A B + 1 := by dsimp only [β]; ring
              rcases hsmall with hsu | hsv
              · have hv_le : v'.length ≤ n * max A B := by
                  have h1 : v'.length * 1 ≤ v'.length * A := Nat.mul_le_mul_left _ hA_pos
                  have h2 : u'.length * B ≤ n * max A B :=
                    Nat.mul_le_mul hsu (le_max_right A B)
                  omega
                omega
              · have hu_le : u'.length ≤ n * max A B := by
                  have h1 : u'.length * 1 ≤ u'.length * B := Nat.mul_le_mul_left _ hB_pos
                  have h2 : v'.length * A ≤ n * max A B :=
                    Nat.mul_le_mul hsv (le_max_left A B)
                  omega
                omega
            have h1 := abs_heightDelta_le_length V u'
            have h2 := abs_heightDelta_le_length V v'
            rw [abs_le] at h1 h2
            omega
          · push Not at hsmall
            have h0_lt : 0 < s.height := by cases s <;> simp
            have hfit : ∀ k : Fin s.height,
                (pref k).toContext.left.length ≤ u'.length ∧
                (pref k).toContext.right.length ≤ v'.length →
                ∃ s₁ t₁, u' = (pref k).toContext.left ++ s₁ ∧
                  v' = t₁ ++ (pref k).toContext.right := by
              intro k ⟨hl, hr⟩
              have hpre_l : ∃ rem, c.left = (pref k).toContext.left ++ rem := by
                cases htk : tail k with
                | none =>
                  have hs := htail k; rw [htk] at hs
                  exact ⟨[], by rw [← hs_ctx, hs]; simp⟩
                | some t =>
                  rcases t with ⟨a, b, r'⟩
                  have hs := htail k; rw [htk] at hs
                  exact ⟨[a.1] ++ r'.toContext.left, by
                    rw [← hs_ctx, hs.1]; simp [List.append_assoc]⟩
              have hpre_r : ∃ rem, c.right = rem ++ (pref k).toContext.right := by
                cases htk : tail k with
                | none =>
                  have hs := htail k; rw [htk] at hs
                  exact ⟨[], by rw [← hs_ctx, hs]; simp⟩
                | some t =>
                  rcases t with ⟨a, b, r'⟩
                  have hs := htail k; rw [htk] at hs
                  exact ⟨r'.toContext.right ++ [b.1], by
                    rw [← hs_ctx, hs.1]; simp [List.append_assoc]⟩
              obtain ⟨rem_l, hrl⟩ := hpre_l
              obtain ⟨rem_r, hrr⟩ := hpre_r
              have hu_pre : (pref k).toContext.left = u'.take (pref k).toContext.left.length := by
                have htk := congrArg (List.take (pref k).toContext.left.length)
                  (hrl.symm.trans hu_eq)
                rw [List.take_left, List.take_append_of_le_length hl] at htk
                exact htk
              have hv_suff : (pref k).toContext.right =
                  v'.drop (v'.length - (pref k).toContext.right.length) := by
                have hrev := congrArg List.reverse (hrr.symm.trans hv_eq)
                simp only [List.reverse_append] at hrev
                have htk := congrArg (List.take (pref k).toContext.right.length) hrev
                rw [show (pref k).toContext.right.length = (pref k).toContext.right.reverse.length
                    by simp, List.take_left,
                  List.take_append_of_le_length
                    (by simp only [List.length_reverse]; exact hr)] at htk
                have hrev2 := congrArg List.reverse htk
                rw [List.reverse_reverse, List.reverse_take] at hrev2
                simpa using hrev2
              exact ⟨u'.drop (pref k).toContext.left.length,
                v'.take (v'.length - (pref k).toContext.right.length),
                (List.take_append_drop _ u').symm.trans (congrArg (· ++ _) hu_pre.symm),
                (List.take_append_drop _ v').symm.trans (congrArg (_ ++ ·) hv_suff.symm)⟩
            let Sgood : Finset (Fin s.height) :=
              Finset.univ.filter fun k =>
                (pref k).toContext.left.length ≤ u'.length ∧
                (pref k).toContext.right.length ≤ v'.length
            have h0_mem : ⟨0, h0_lt⟩ ∈ Sgood := by
              have h0_bd : (pref ⟨0, h0_lt⟩).hillsBoundedBy n := by
                cases ht0 : tail ⟨0, h0_lt⟩ with
                | none => have h := htail ⟨0, h0_lt⟩; rw [ht0] at h; exact h ▸ hbd
                | some t =>
                  rcases t with ⟨a, b, r'⟩
                  have h := htail ⟨0, h0_lt⟩; rw [ht0] at h; exact (h.2.2 n hbd).1
              have h0_len : (pref ⟨0, h0_lt⟩).toContext.left.length ≤ n ∧
                  (pref ⟨0, h0_lt⟩).toContext.right.length ≤ n := by
                cases hp0 : pref ⟨0, h0_lt⟩ with
                | base x₁ y₁ =>
                  rw [hp0] at h0_bd
                  exact h0_bd
                | step _ _ _ _ _ _ rest =>
                  have hrest_pos : 1 ≤ rest.height := by
                    cases rest <;> simp
                  have := hpref_h ⟨0, h0_lt⟩
                  rw [hp0] at this; simp at this; omega
              simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            let kmax : Fin s.height := Sgood.max' ⟨⟨0, h0_lt⟩, h0_mem⟩
            have hkmax_mem : kmax ∈ Sgood := Finset.max'_mem Sgood ⟨⟨0, h0_lt⟩, h0_mem⟩
            have hkmax_fit : (pref kmax).toContext.left.length ≤ u'.length ∧
                (pref kmax).toContext.right.length ≤ v'.length :=
              (Finset.mem_filter.mp hkmax_mem).2
            obtain ⟨s₁, t₁, hu'_split, hv'_split⟩ := hfit kmax hkmax_fit
            have hkmax_lt : kmax.val + 1 < s.height := by
              by_contra hge
              have hkeq : kmax.val + 1 = s.height := by have := kmax.isLt; omega
              cases htk : tail kmax with
              | none =>
                have h := htail kmax; rw [htk] at h
                rw [← h, hs_ctx] at hkmax_fit; omega
              | some t =>
                rcases t with ⟨a, b, r'⟩
                have h := htail kmax; rw [htk] at h
                have hp := hpref_h kmax
                have hr'_pos : 1 ≤ r'.height := by cases r' <;> simp
                omega
            have hmin_le : min s₁.length t₁.length ≤ n := by
              let knext : Fin s.height := ⟨kmax.val + 1, hkmax_lt⟩
              have hnot_mem : knext ∉ Sgood := by
                intro hmem
                have hle := Finset.le_max' Sgood knext hmem
                have : knext.val ≤ kmax.val := hle
                dsimp only [knext] at this; omega
              simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
                not_le] at hnot_mem
              cases htk : tail kmax with
              | none =>
                have h := htail kmax; rw [htk] at h
                have hp := hpref_h kmax; rw [← h] at hp; omega
              | some t =>
                rcases t with ⟨a, b, r'⟩
                have h := htail kmax; rw [htk] at h
                obtain ⟨hctx_k, hht_k, hbd_k⟩ := h
                have hr'_bd := (hbd_k n hbd).2
                have hstep_len :
                    (pref knext).toContext.left.length ≤ (pref kmax).toContext.left.length + 1 + n ∧
                    (pref knext).toContext.right.length ≤
                      (pref kmax).toContext.right.length + 1 + n := by
                  have hsplit_r' : ∃ (x_n y_n : WellMatchedWord V),
                      x_n.val.length ≤ n ∧ y_n.val.length ≤ n ∧
                      ((pref kmax).appendCallRet a.1 b.1 a.2 b.2 (.base x_n y_n)).toContext =
                        (pref knext).toContext := by
                    cases r' with
                    | base x_n y_n =>
                      refine ⟨x_n, y_n, hr'_bd.1, hr'_bd.2, ?_⟩
                      have h1 := ((pref kmax).appendCallRet_spec a.1 b.1 a.2 b.2 (.base x_n y_n)).1
                      rw [h1, ← hctx_k]
                      cases htn : tail knext with
                      | none =>
                        have hn := htail knext; rw [htn] at hn; rw [← hn]
                      | some t2 =>
                        rcases t2 with ⟨_, _, r2⟩
                        have hn := htail knext; rw [htn] at hn
                        have hp1 := hpref_h kmax; have hp2 := hpref_h knext
                        have hkval : knext.val = kmax.val + 1 := rfl
                        have hr2_pos : 1 ≤ r2.height := by
                          cases r2 <;> simp
                        simp at hht_k; omega
                    | step x_n y_n a2 b2 ha2 hb2 r2 =>
                      refine ⟨x_n, y_n, hr'_bd.1, hr'_bd.2.1, ?_⟩
                      let p_cand := (pref kmax).appendCallRet a.1 b.1 a.2 b.2 (.base x_n y_n)
                      have hp_cand_ctx :=
                        ((pref kmax).appendCallRet_spec a.1 b.1 a.2 b.2 (.base x_n y_n)).1
                      have hs_eq1 :
                          (p_cand.appendCallRet a2 b2 ha2 hb2 r2).toContext = s.toContext := by
                        rw [(p_cand.appendCallRet_spec a2 b2 ha2 hb2 r2).1, hp_cand_ctx, hctx_k]
                        simp [mul_assoc]
                      cases htn : tail knext with
                      | none =>
                        have hn := htail knext; rw [htn] at hn
                        have hp1 := hpref_h kmax; have hp2 := hpref_h knext
                        have hkval : knext.val = kmax.val + 1 := rfl
                        have hr2_pos : 1 ≤ r2.height := by
                          cases r2 <;> simp
                        simp at hht_k; rw [← hn] at hp2; omega
                      | some t2 =>
                        rcases t2 with ⟨a3, b3, r3⟩
                        have hn := htail knext; rw [htn] at hn
                        have hs_eq2 :
                            ((pref knext).appendCallRet a3.1 b3.1 a3.2 b3.2 r3).toContext =
                              s.toContext := by
                          rw [((pref knext).appendCallRet_spec a3.1 b3.1 a3.2 b3.2 r3).1, ← hn.1]
                        have hboth :
                            p_cand.appendCallRet a2 b2 ha2 hb2 r2 =
                              (pref knext).appendCallRet a3.1 b3.1 a3.2 b3.2 r3 :=
                          stairFactorization_unique (hs_eq1.trans hs_eq2.symm)
                        have hsame_pref : ∀ (p₁ p₂ r₁' r₂' : StairFactorization V)
                            (c₁ d₁ c₂ d₂ : α) hc₁ hd₁ hc₂ hd₂,
                            p₁.height = p₂.height →
                            p₁.appendCallRet c₁ d₁ hc₁ hd₁ r₁' =
                              p₂.appendCallRet c₂ d₂ hc₂ hd₂ r₂' →
                            p₁ = p₂ := by
                          intro p₁
                          induction p₁ with
                          | base u₁ v₁ =>
                            intro p₂ _ _ _ _ _ _ _ _ _ _ hph heqp
                            cases p₂ with
                            | base u₂ v₂ =>
                              dsimp only [StairFactorization.appendCallRet] at heqp
                              injection heqp with hx hy _ _ _
                              rw [hx, hy]
                            | step _ _ _ _ _ _ r₂'' =>
                              have : 1 ≤ r₂''.height := by
                                cases r₂'' <;> simp
                              simp at hph; omega
                          | step u₁ v₁ c₁' d₁' hc₁' hd₁' rest₁ ihp =>
                            intro p₂ r₁' r₂' c₁ d₁ c₂ d₂ hc₁ hd₁ hc₂ hd₂ hph heqp
                            cases p₂ with
                            | base _ _ =>
                              have : 1 ≤ rest₁.height := by
                                cases rest₁ <;> simp
                              simp at hph; omega
                            | step u₂ v₂ c₂' d₂' hc₂' hd₂' rest₂ =>
                              dsimp only [StairFactorization.appendCallRet] at heqp
                              injection heqp with hx hy ha_eq hb_eq hrest_eq
                              subst hx; subst hy; subst ha_eq; subst hb_eq
                              have hrest_h : rest₁.height = rest₂.height := by
                                simp at hph; omega
                              rw [ihp rest₂ r₁' r₂' c₁ d₁ c₂ d₂ hc₁ hd₁ hc₂ hd₂ hrest_h hrest_eq]
                        have hp_eq_h : p_cand.height = (pref knext).height := by
                          have h1 :=
                            ((pref kmax).appendCallRet_spec a.1 b.1 a.2 b.2 (.base x_n y_n)).2.1
                          have hp1 := hpref_h kmax; have hp2 := hpref_h knext
                          have hkval : knext.val = kmax.val + 1 := rfl
                          dsimp only [p_cand]
                          simp only [StairFactorization.height_base
                            ] at h1; omega
                        have hpeq := hsame_pref p_cand (pref knext) r2 r3 a2 b2 a3.1 b3.1 ha2 hb2
                          a3.2 b3.2 hp_eq_h hboth
                        exact congrArg StairFactorization.toContext hpeq
                  obtain ⟨x_n, y_n, hxn, hyn, hcand⟩ := hsplit_r'
                  rw [← hcand, ((pref kmax).appendCallRet_spec a.1 b.1 a.2 b.2 (.base x_n y_n)).1]
                  simp only [Context.mul_left, Context.mul_right, Context.ofCallRet_left,
                    Context.ofCallRet_right,
                    StairFactorization.toContext_base,
                      Context.ofPair_left, Context.ofPair_right, List.length_append,
                    List.length_singleton]
                  omega
                have hlu : u'.length = (pref kmax).toContext.left.length + s₁.length := by
                  rw [hu'_split, List.length_append]
                have hlv : v'.length = t₁.length + (pref kmax).toContext.right.length := by
                  rw [hv'_split, List.length_append]
                rcases hnot_mem with hgt_l | hgt_r
                · exact le_trans (min_le_left _ _) (by omega)
                · exact le_trans (min_le_right _ _) (by omega)
            cases htk : tail kmax with
            | none =>
              have h := htail kmax; rw [htk] at h
              have hp := hpref_h kmax; rw [← h] at hp; omega
            | some t =>
              rcases t with ⟨a, b, r'⟩
              have h := htail kmax; rw [htk] at h
              obtain ⟨hctx_k, _, hbd_k⟩ := h
              obtain ⟨r_short, hr_img, hr_bd, hr_h⟩ :=
                exists_short_stair_same_image f n r'.height r' le_rfl (hbd_k n hbd).2
              let c_g : Context V := Context.ofCallRet a.2 b.2 * r_short.toContext
              let c_new : Context V := (pref kmax).toContext * c_g
              have hc_new_mem : c_new ∈ stabCtx f e := by
                change e * f.toFunO c_new = e
                have himg : f.toFunO c_new = f.toFunO c := by
                  rw [← hs_ctx, hctx_k]
                  simp only [c_new, c_g, map_mul, hr_img, mul_assoc]
                rw [himg]; exact hc
              have hd_new : 0 < c_new.delta := by
                simp only [c_new, c_g, Context.delta_mul]
                have h1 := (pref kmax).toContext.delta_nonneg
                have h2 := r_short.toContext.delta_nonneg
                have h3 : (Context.ofCallRet a.2 b.2).delta = 1 := by
                  simp [Context.delta_eq, V.letterDelta_call a.2]
                omega
              have hrat_new : (c_new.left.length : ℚ) / (c_new.right.length : ℚ) = r :=
                isLengthSynchronousSet_iff_rat.mp hls c_new hc_new_mem c₀ hc₀ hd_new hd₀
              have hcg_len : c_g.left.length ≤ 1 + Fintype.card E.O * (n + 1) ∧
                  c_g.right.length ≤ 1 + Fintype.card E.O * (n + 1) := by
                obtain ⟨hl, hr⟩ := stairFactor_lengths_le_of_hillsBounded r_short hr_bd
                simp only [c_g, Context.mul_left, Context.mul_right, Context.ofCallRet_left,
                  Context.ofCallRet_right,
                  List.length_append, List.length_singleton]
                have hmul : r_short.height * (n + 1) ≤ Fintype.card E.O * (n + 1) :=
                  Nat.mul_le_mul_right (n + 1) hr_h
                omega
              have hlin : (s₁.length : ℚ) - (c_g.left.length : ℚ) =
                  r * ((t₁.length : ℚ) - (c_g.right.length : ℚ)) := by
                have hv'_ne' : (v'.length : ℚ) ≠ 0 := by
                  have := List.length_pos_of_ne_nil hv'_ne; positivity
                have hvn_ne : (c_new.right.length : ℚ) ≠ 0 := by
                  have := (c_new.lengths_pos_of_delta_pos hd_new).2; positivity
                have eq1 : (u'.length : ℚ) = r * (v'.length : ℚ) :=
                  (div_eq_iff hv'_ne').mp hrat'
                have eq2 : (c_new.left.length : ℚ) = r * (c_new.right.length : ℚ) :=
                  (div_eq_iff hvn_ne).mp hrat_new
                have hlu' : (u'.length : ℚ) =
                    ((pref kmax).toContext.left.length : ℚ) + (s₁.length : ℚ) := by
                  exact_mod_cast (by rw [hu'_split, List.length_append] :
                    u'.length = (pref kmax).toContext.left.length + s₁.length)
                have hlv' : (v'.length : ℚ) =
                    (t₁.length : ℚ) + ((pref kmax).toContext.right.length : ℚ) := by
                  exact_mod_cast (by rw [hv'_split, List.length_append] :
                    v'.length = t₁.length + (pref kmax).toContext.right.length)
                have hln : (c_new.left.length : ℚ) =
                    ((pref kmax).toContext.left.length : ℚ) + (c_g.left.length : ℚ) := by
                  exact_mod_cast (by simp [c_new] :
                    c_new.left.length = (pref kmax).toContext.left.length + c_g.left.length)
                have hrn : (c_new.right.length : ℚ) =
                    (c_g.right.length : ℚ) + ((pref kmax).toContext.right.length : ℚ) := by
                  exact_mod_cast (by simp [c_new] :
                    c_new.right.length = c_g.right.length + (pref kmax).toContext.right.length)
                rw [mul_sub]; rw [hlu', hlv', mul_add] at eq1; rw [hln, hrn, mul_add] at eq2
                linarith
              have hst_bound : s₁.length + t₁.length ≤ β := by
                have hr_le : r ≤ (max A B : ℚ) := by
                  dsimp only [r]
                  have hB1 : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB_pos
                  calc (A : ℚ) / (B : ℚ) ≤ (A : ℚ) / 1 :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity) hB1
                    _ = (A : ℚ) := div_one _
                    _ ≤ (max A B : ℚ) := by exact_mod_cast le_max_left A B
                have hrinv_le : (1 : ℚ) / r ≤ (max A B : ℚ) := by
                  dsimp only [r]
                  rw [one_div_div]
                  have hA1 : (1 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA_pos
                  calc (B : ℚ) / (A : ℚ) ≤ (B : ℚ) / 1 :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity) hA1
                    _ = (B : ℚ) := div_one _
                    _ ≤ (max A B : ℚ) := by exact_mod_cast le_max_right A B
                have hmax_pos : (1 : ℚ) ≤ (max A B : ℚ) := by
                  exact_mod_cast le_trans hA_pos (le_max_left A B)
                have hsum_q : (s₁.length : ℚ) + (t₁.length : ℚ) ≤ (β : ℚ) := by
                  rcases le_total s₁.length t₁.length with hle_st | hle_ts
                  · have hs_le : (s₁.length : ℚ) ≤ (n : ℚ) := by
                      have h1 : s₁.length ≤ n := by rw [← min_eq_left hle_st]; exact hmin_le
                      exact_mod_cast h1
                    have ht_eq : (t₁.length : ℚ) =
                        (c_g.right.length : ℚ) + ((s₁.length : ℚ) - (c_g.left.length : ℚ)) / r := by
                      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
                      field_simp [hr_ne] at hlin ⊢; linarith
                    have ht_le : (t₁.length : ℚ) ≤
                        1 + (Fintype.card E.O * (n + 1) : ℚ) + (n : ℚ) * (max A B : ℚ) := by
                      have h1 : ((s₁.length : ℚ) - (c_g.left.length : ℚ)) / r ≤ (n : ℚ) / r := by
                        apply div_le_div_of_nonneg_right _ (le_of_lt hr_pos)
                        have : (0 : ℚ) ≤ (c_g.left.length : ℚ) := by positivity
                        linarith
                      have h2 : (n : ℚ) / r ≤ (n : ℚ) * (max A B : ℚ) := by
                        rw [div_eq_mul_one_div]
                        exact mul_le_mul_of_nonneg_left hrinv_le (by positivity)
                      have h3 : (c_g.right.length : ℚ) ≤
                          1 + (Fintype.card E.O * (n + 1) : ℚ) := by
                        exact_mod_cast hcg_len.2
                      linarith
                    have hβ_eq : (β : ℚ) = ((n : ℚ) + 1) *
                        ((Fintype.card E.O : ℚ) + (max A B : ℚ) + 1) := by
                      dsimp only [β]; push_cast; ring
                    nlinarith
                  · have ht_le : (t₁.length : ℚ) ≤ (n : ℚ) := by
                      have h1 : t₁.length ≤ n := by rw [← min_eq_right hle_ts]; exact hmin_le
                      exact_mod_cast h1
                    have hs_le : (s₁.length : ℚ) ≤
                        1 + (Fintype.card E.O * (n + 1) : ℚ) + (n : ℚ) * (max A B : ℚ) := by
                      have h1 : r * ((t₁.length : ℚ) - (c_g.right.length : ℚ)) ≤ r * (n : ℚ) := by
                        apply mul_le_mul_of_nonneg_left _ (le_of_lt hr_pos)
                        have : (0 : ℚ) ≤ (c_g.right.length : ℚ) := by positivity
                        linarith
                      have h2 : r * (n : ℚ) ≤ (max A B : ℚ) * (n : ℚ) :=
                        mul_le_mul_of_nonneg_right hr_le (by positivity)
                      have h3 : (c_g.left.length : ℚ) ≤
                          1 + (Fintype.card E.O * (n + 1) : ℚ) := by
                        exact_mod_cast hcg_len.1
                      linarith
                    have hβ_eq : (β : ℚ) = ((n : ℚ) + 1) *
                        ((Fintype.card E.O : ℚ) + (max A B : ℚ) + 1) := by
                      dsimp only [β]; push_cast; ring
                    nlinarith
                exact_mod_cast hsum_q
              -- Finally: `Δ(u') + Δ(v') = Δ(s₁) + Δ(t₁)` since `Δ(pref.left) + Δ(pref.right) = 0`!
              have hdel_eq : heightDelta V u' + heightDelta V v' =
                  heightDelta V s₁ + heightDelta V t₁ := by
                rw [hu'_split, hv'_split, heightDelta_append, heightDelta_append]
                have h0 := (pref kmax).toContext.wellMatched.heightDelta_eq_zero
                rw [heightDelta_append] at h0
                omega
              have h1 := abs_heightDelta_le_length V s₁
              have h2 := abs_heightDelta_le_length V t₁
              rw [abs_le] at h1 h2
              omega
      · -- Point 2(c)
        intro p u' q hfac hlen
        rw [← stairFactor_toContext c] at hfac
        exact stairFactor_left_factor_delta_pos (stairFactor c) hbd hfac (by omega)
      · -- Point 2(d)
        intro p v' q hfac hlen
        rw [← stairFactor_toContext c] at hfac
        exact stairFactor_right_factor_delta_neg (stairFactor c) hbd hfac (by omega)
    · -- Vacuous case: no `c ∈ stabCtx f e` has `0 < c.delta`.
      push Not at hex
      refine ⟨1, 0, 1, by norm_num, by omega, fun c hc hd => absurd hd (not_lt.mpr (hex c hc))⟩
  · -- Converse: 2(a) directly implies length-synchronicity!
    rintro ⟨r, β, γ, _, _, hprop⟩
    rw [isLengthSynchronousSet_iff_rat]
    intro c₁ h1 c₂ h2 hd₁ hd₂
    exact (hprop c₁ h1 hd₁).1.trans (hprop c₂ h2 hd₂).1.symm


end Papers.arxiv_2302_13116
