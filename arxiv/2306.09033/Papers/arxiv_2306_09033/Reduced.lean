module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoham Letzter, Natasha Morrison, "Directed
   cycles with zero weight in Zpk", arXiv:2306.09033, https://arxiv.org/abs/2306.09033, DOI:
   https://doi.org/10.1016/j.jctb.2024.05.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09033.Defs
public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Combinatorics.Additive.AdditiveBasis
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduced Multisets and the Upper Bound on $h_p(k)$

Formalization of Section 2 (`sec:reduced`) of Letzter and Morrison, *Directed cycles with zero
weight in $\mathbb{Z}_p^k$* (`arXiv:2306.09033`), establishing the basic properties of reduced
multisets (`obs:reduced`), Edmonds' matroid packing theorem (`thm:matroid`) and its vector-space
multiset corollary (`cor:matroid`), the Alon–Linial–Meshulam additive base theorem
(`thm:additive-base`) together with its $k = 1$ boundary counterexample and sharp repairs, and
the main upper bound $h_p(k) \le (p - 1)(\log_2 k + 1)k$ (`thm:reduced-upper`).

## Main declarations

- `IsReduced.map_linearMap_of_injective`, `hp_add_le`, `hp_zero`, `hp_mono`, `hp_one`,
  `hp_ge_mul_pred`, `isReduced_zmod_two_iff`, `hp_two`: items (iv)–(viii) of `obs:reduced`.
- `IsReduced.card_le_hp_of_linearEquiv`, `IsReduced.card_le_hp_of_finiteDimensional`,
  `IsReduced.card_le_hp_finrank`: subspace and quotient-space bounds on reduced multisets.
- `edmonds_matroid_packing`, `multiset_exists_disjoint_bases_iff`: `thm:matroid` and
  `cor:matroid`.
- `additive_base_counterexample_k_one`, `additive_base_of_two_le`, `additive_base_of_one_le`:
  the $k = 1$ boundary counterexample and sharp repairs for `thm:additive-base`.
- `hp_le_upper`: Theorem `thm:reduced-upper`, $h_p(k) \le (p - 1)(\log_2 k + 1)k$.

## Source correspondence

- Section 2 (`sec:reduced`), `zero-cycle4.tex:226-289`: `obs:reduced` items (iv)–(viii).
- Section 2.1, `zero-cycle4.tex:291-334`: `thm:matroid`, `cor:matroid`, `thm:additive-base`,
  and `thm:reduced-upper`.

## Formalization Notes

In `thm:additive-base` (`zero-cycle4.tex:317-319`), the condition
$\ell \ge (p - 1)\log_2 k + (p - 2)$ fails at $k = 1$ for odd primes $p$ (witnessed by
`additive_base_counterexample_k_one` at $p = 3, k = 1, \ell = 1$). Both the repaired statement
for $k \ge 2$ (`additive_base_of_two_le`) and the unconditional statement with $p - 1$ for
$k \ge 1$ (`additive_base_of_one_le`) are proved under standard Lean axioms; the proof of
`thm:reduced-upper` only invokes `thm:additive-base` for $k \ge 2$.
-/

namespace Papers.arxiv_2306_09033

open scoped Function

public section

section ReducedObservations

/-- Observation `obs:reduced` (iv) (`itm:reduced-map`): an injective linear map preserves
reducedness of multisets. -/
theorem IsReduced.map_linearMap_of_injective {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {S : Multiset M} (hS : IsReduced S) (f : M →ₗ[R] N) (hf : Function.Injective f) :
    IsReduced (S.map f) :=
  hS.map_of_injective f.toAddMonoidHom hf

private lemma exists_add_split_of_le_add' {α : Type*} {R T D : Multiset α}
    (hR : R ≤ T + D) : ∃ R₁ R₂ : Multiset α, R₁ ≤ T ∧ R₂ ≤ D ∧ R = R₁ + R₂ := by
  induction R using Multiset.induction generalizing T D with
  | empty => exact ⟨0, 0, Multiset.zero_le _, Multiset.zero_le _, rfl⟩
  | cons a R ih =>
    have ha : a ∈ T + D := Multiset.mem_of_le hR (Multiset.mem_cons_self a R)
    rcases Multiset.mem_add.mp ha with haT | haD
    · obtain ⟨T₀, rfl⟩ := Multiset.exists_cons_of_mem haT
      have hR' : R ≤ T₀ + D := by
        rw [Multiset.cons_add] at hR
        exact (Multiset.cons_le_cons_iff a).mp hR
      obtain ⟨R₁, R₂, h1, h2, rfl⟩ := ih hR'
      exact ⟨a ::ₘ R₁, R₂, Multiset.cons_le_cons a h1, h2, (Multiset.cons_add a R₁ R₂).symm⟩
    · obtain ⟨D₀, rfl⟩ := Multiset.exists_cons_of_mem haD
      have hR' : R ≤ T + D₀ := by
        rw [Multiset.add_cons] at hR
        exact (Multiset.cons_le_cons_iff a).mp hR
      obtain ⟨R₁, R₂, h1, h2, rfl⟩ := ih hR'
      exact ⟨R₁, a ::ₘ R₂, h1, Multiset.cons_le_cons a h2, (Multiset.add_cons a R₁ R₂).symm⟩

private lemma exists_le_of_le_map' {α β : Type*} (f : α → β) {S : Multiset α} {Q : Multiset β}
    (hQ : Q ≤ S.map f) : ∃ R ≤ S, R.map f = Q := by
  induction Q using Multiset.induction generalizing S with
  | empty => exact ⟨0, Multiset.zero_le S, rfl⟩
  | cons b Q ih =>
    have hb : b ∈ S.map f := Multiset.mem_of_le hQ (Multiset.mem_cons_self b Q)
    obtain ⟨a, haS, rfl⟩ := Multiset.mem_map.mp hb
    obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem haS
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at hQ
    obtain ⟨R, hRS', rfl⟩ := ih hQ
    exact ⟨a ::ₘ R, Multiset.cons_le_cons a hRS', Multiset.map_cons f a R⟩

private lemma isReduced_prod_add {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {S : Multiset A} {T : Multiset B} (hS : IsReduced S) (hT : IsReduced T) :
    IsReduced (S.map (AddMonoidHom.inl A B) + T.map (AddMonoidHom.inr A B)) := by
  rw [isReduced_def]
  intro r hr R' hcons
  rcases Multiset.mem_add.mp hr with hrS | hrT
  · obtain ⟨s, hsS, rfl⟩ := Multiset.mem_map.mp hrS
    obtain ⟨S', hSS'⟩ := Multiset.exists_cons_of_mem hsS
    have hR' : R' = S'.map (AddMonoidHom.inl A B) + T.map (AddMonoidHom.inr A B) := by
      have h1 : AddMonoidHom.inl A B s ::ₘ R' =
          AddMonoidHom.inl A B s ::ₘ
            (S'.map (AddMonoidHom.inl A B) + T.map (AddMonoidHom.inr A B)) := by
        rw [← hcons, hSS', Multiset.map_cons, Multiset.cons_add]
      exact (Multiset.cons_inj_right _).mp h1
    subst hR'
    obtain ⟨x, ⟨Q, hQS, rfl⟩, hxS'⟩ := (isReduced_def S ▸ hS) s hsS S' hSS'
    refine ⟨(Q.sum, (0 : B)), ⟨Q.map (AddMonoidHom.inl A B),
      (Multiset.map_le_map hQS).trans (Multiset.le_add_right _ _), ?_⟩, ?_⟩
    · rw [← map_multiset_sum]; rfl
    · rintro ⟨U, hU, hUsum⟩
      obtain ⟨U₁, U₂, hU₁, hU₂, rfl⟩ := exists_add_split_of_le_add' hU
      obtain ⟨Q₁, hQ₁, rfl⟩ := exists_le_of_le_map' (AddMonoidHom.inl A B) hU₁
      obtain ⟨Q₂, _, rfl⟩ := exists_le_of_le_map' (AddMonoidHom.inr A B) hU₂
      rw [Multiset.sum_add, ← map_multiset_sum, ← map_multiset_sum] at hUsum
      have h1 : Q₁.sum = Q.sum := by
        have := congrArg Prod.fst hUsum
        simpa using this
      exact hxS' ⟨Q₁, hQ₁, h1⟩
  · obtain ⟨t, htT, rfl⟩ := Multiset.mem_map.mp hrT
    obtain ⟨T', hTT'⟩ := Multiset.exists_cons_of_mem htT
    have hR' : R' = S.map (AddMonoidHom.inl A B) + T'.map (AddMonoidHom.inr A B) := by
      have h1 : AddMonoidHom.inr A B t ::ₘ R' =
          AddMonoidHom.inr A B t ::ₘ
            (S.map (AddMonoidHom.inl A B) + T'.map (AddMonoidHom.inr A B)) := by
        rw [← hcons, hTT', Multiset.map_cons, Multiset.add_cons]
      exact (Multiset.cons_inj_right _).mp h1
    subst hR'
    obtain ⟨y, ⟨Q, hQT, rfl⟩, hyT'⟩ := (isReduced_def T ▸ hT) t htT T' hTT'
    refine ⟨((0 : A), Q.sum), ⟨Q.map (AddMonoidHom.inr A B),
      (Multiset.map_le_map hQT).trans (Multiset.le_add_left _ _), ?_⟩, ?_⟩
    · rw [← map_multiset_sum]; rfl
    · rintro ⟨U, hU, hUsum⟩
      obtain ⟨U₁, U₂, hU₁, hU₂, rfl⟩ := exists_add_split_of_le_add' hU
      obtain ⟨Q₁, _, rfl⟩ := exists_le_of_le_map' (AddMonoidHom.inl A B) hU₁
      obtain ⟨Q₂, hQ₂, rfl⟩ := exists_le_of_le_map' (AddMonoidHom.inr A B) hU₂
      rw [Multiset.sum_add, ← map_multiset_sum, ← map_multiset_sum] at hUsum
      have h2 : Q₂.sum = Q.sum := by
        have := congrArg Prod.snd hUsum
        simpa using this
      exact hyT' ⟨Q₂, hQ₂, h2⟩

private def prodAddEquivFinAdd (p k l : ℕ) :
    ((Fin k → ZMod p) × (Fin l → ZMod p)) ≃+ (Fin (k + l) → ZMod p) where
  toFun xy i := (finSumFinEquiv.symm i).elim xy.1 xy.2
  invFun z := (fun i ↦ z (finSumFinEquiv (Sum.inl i)), fun j ↦ z (finSumFinEquiv (Sum.inr j)))
  left_inv := by
    rintro ⟨x, y⟩
    ext i <;> simp
  right_inv := by
    intro z
    ext i
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      have h : finSumFinEquiv (Sum.inl a) = i := by
        rw [← hi, Equiv.apply_symm_apply]
      change Sum.elim (fun j ↦ z (finSumFinEquiv (Sum.inl j)))
        (fun j ↦ z (finSumFinEquiv (Sum.inr j))) (finSumFinEquiv.symm i) = z i
      rw [hi, Sum.elim_inl, h]
    | inr b =>
      have h : finSumFinEquiv (Sum.inr b) = i := by
        rw [← hi, Equiv.apply_symm_apply]
      change Sum.elim (fun j ↦ z (finSumFinEquiv (Sum.inl j)))
        (fun j ↦ z (finSumFinEquiv (Sum.inr j))) (finSumFinEquiv.symm i) = z i
      rw [hi, Sum.elim_inr, h]
  map_add' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    ext i
    simp only [Pi.add_apply]
    cases finSumFinEquiv.symm i <;> rfl

/-- Observation `obs:reduced` (v) (`itm:reduced-sub-additive`): $h_p(k) + h_p(\ell) \le
h_p(k + \ell)$. -/
theorem hp_add_le (p k l : ℕ) [NeZero p] : hp p k + hp p l ≤ hp p (k + l) := by
  obtain ⟨S, hS, hScard⟩ := exists_reduced_card_eq_hp p k
  obtain ⟨T, hT, hTcard⟩ := exists_reduced_card_eq_hp p l
  let R := S.map (AddMonoidHom.inl (Fin k → ZMod p) (Fin l → ZMod p)) +
    T.map (AddMonoidHom.inr (Fin k → ZMod p) (Fin l → ZMod p))
  have hR : IsReduced R := isReduced_prod_add hS hT
  let e := prodAddEquivFinAdd p k l
  have hRe : IsReduced (R.map e) := hR.map_of_injective e.toAddMonoidHom e.injective
  have hle := hRe.card_le_hp
  simpa [R, hScard, hTcard] using hle

/-- Base dimension $h_p(0) = 0$. -/
@[simp]
theorem hp_zero (p : ℕ) [NeZero p] : hp p 0 = 0 := by
  have hle : hp p 0 ≤ 0 := hp_le_of_forall fun S hS ↦ by
    have hlt := hS.card_lt_fintype_card
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_zero] at hlt
    omega
  omega

/-- Monotonicity of $h_p(k)$ in the dimension $k$. -/
theorem hp_mono {p k l : ℕ} [NeZero p] (h : k ≤ l) : hp p k ≤ hp p l := by
  have hadd := hp_add_le p k (l - k)
  rw [Nat.add_sub_of_le h] at hadd
  omega

/-- Observation `obs:reduced` (vi) (`itm:reduced-dim-1`): $h_p(1) = p - 1$. -/
theorem hp_one (p : ℕ) [NeZero p] : hp p 1 = p - 1 := by
  apply le_antisymm
  · exact hp_le_of_forall fun S hS ↦ by
      have hlt := hS.card_lt_fintype_card
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ZMod.card p, pow_one] at hlt
      omega
  · let v : Fin 1 → ZMod p := fun _ ↦ 1
    let S : Multiset (Fin 1 → ZMod p) := Multiset.replicate (p - 1) v
    have hS : IsReduced S := by
      rw [isReduced_def]
      intro s hs T hcons
      have hsv : s = v := Multiset.eq_of_mem_replicate hs
      subst hsv
      have hppos : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
      have hp2 : 2 ≤ p := by
        have hcard : 0 < S.card := Multiset.card_pos_iff_exists_mem.mpr ⟨v, hs⟩
        simp only [S, Multiset.card_replicate] at hcard
        omega
      have hT : T = Multiset.replicate (p - 2) v := by
        have hS' : S = v ::ₘ Multiset.replicate (p - 2) v := by
          simp only [S]
          have : p - 1 = (p - 2) + 1 := by omega
          rw [this, Multiset.replicate_succ]
        rw [hS'] at hcons
        exact (Multiset.cons_inj_right v).mp hcons.symm
      subst hT
      refine ⟨S.sum, ⟨S, le_rfl, rfl⟩, ?_⟩
      rintro ⟨R, hRT, hRsum⟩
      obtain ⟨m, hmle, rfl⟩ := Multiset.le_replicate_iff.mp hRT
      have h0 := congrFun hRsum 0
      simp only [S, Multiset.sum_replicate, nsmul_eq_mul, Pi.mul_apply,
        Pi.natCast_apply, v, mul_one] at h0
      have hv1 : (m : ZMod p).val = m := ZMod.val_natCast_of_lt (by omega)
      have hv2 : ((p - 1 : ℕ) : ZMod p).val = p - 1 := ZMod.val_natCast_of_lt (by omega)
      have hval : (m : ZMod p).val = ((p - 1 : ℕ) : ZMod p).val := congrArg ZMod.val h0
      rw [hv1, hv2] at hval
      omega
    have hle := hS.card_le_hp
    simpa [S] using hle

/-- Observation `obs:reduced` (viii) (`itm:reduced-lower-bound`): $k(p - 1) \le h_p(k)$. -/
theorem hp_ge_mul_pred (p k : ℕ) [NeZero p] : k * (p - 1) ≤ hp p k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hp_add_le p k 1
    rw [hp_one p] at h1
    have h2 : (k + 1) * (p - 1) = k * (p - 1) + (p - 1) := by ring
    omega

private lemma subsumFinset_coe_eq_span_zmod_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [DecidableEq V] (S : Multiset V) :
    (S.subsumFinset : Set V) = (Submodule.span (ZMod 2) (S.toFinset : Set V) : Set V) := by
  ext x
  simp only [Multiset.mem_subsumFinset, SetLike.mem_coe]
  constructor
  · rintro ⟨R, hRS, rfl⟩
    induction R using Multiset.induction with
    | empty => exact Submodule.zero_mem _
    | cons a R ih =>
      have ha : a ∈ S := Multiset.mem_of_le hRS (Multiset.mem_cons_self a R)
      have hR : R ≤ S := (Multiset.le_cons_self R a).trans hRS
      rw [Multiset.sum_cons]
      exact Submodule.add_mem _ (Submodule.subset_span (by simpa using ha)) (ih hR)
  · intro hx
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨f, -, hf⟩ := hx
    let u : Finset V := S.toFinset.filter (fun v ↦ f v = 1)
    have huS : u.val ≤ S := by
      rw [Multiset.le_iff_count]
      intro v
      by_cases hv : v ∈ u
      · have hvS : v ∈ S := Multiset.mem_toFinset.mp (Finset.mem_of_mem_filter v hv)
        have h1 : Multiset.count v u.val = 1 := by
          rw [Multiset.count_eq_one_of_mem u.nodup hv]
        have h2 : 1 ≤ Multiset.count v S := Multiset.count_pos.mpr hvS
        omega
      · have h0 : Multiset.count v u.val = 0 := Multiset.count_eq_zero.mpr hv
        omega
    refine ⟨u.val, huS, ?_⟩
    rw [← hf, ← Multiset.map_id' u.val]
    change ∑ v ∈ u, v = ∑ v ∈ S.toFinset, f v • v
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hc : f v = 0 ∨ f v = 1 := by
      generalize f v = c
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Observation `obs:reduced` (vii) (`itm:reduced-p-2`): a multiset in $\mathbb{Z}_2^k$ is
reduced if and only if it has no repeated elements and its underlying set is linearly
independent over $\mathbb{F}_2$. -/
theorem isReduced_zmod_two_iff {k : ℕ} (S : Multiset (Fin k → ZMod 2)) :
    IsReduced S ↔
      S.Nodup ∧ LinearIndependent (ZMod 2) (Subtype.val : S.toFinset → Fin k → ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hS
    have hnd : S.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro s
      by_contra hgt
      push Not at hgt
      have hs : s ∈ S := Multiset.count_pos.mp (by omega)
      have hsE : s ∈ S.erase s := by
        rw [← Multiset.count_pos, Multiset.count_erase_self]
        omega
      have hto : (S.erase s).toFinset = S.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset]
        constructor
        · exact fun hx ↦ Multiset.mem_of_mem_erase hx
        · intro hx
          by_cases hxs : x = s
          · exact hxs ▸ hsE
          · exact (Multiset.mem_erase_of_ne hxs).mpr hx
      have hsub : (S.erase s).subsumFinset = S.subsumFinset := by
        rw [← Finset.coe_inj, subsumFinset_coe_eq_span_zmod_two,
          subsumFinset_coe_eq_span_zmod_two, hto]
      have hlt := (isReduced_iff_card_subsumFinset.mp hS) s hs
      rw [hsub] at hlt
      exact lt_irrefl _ hlt
    refine ⟨hnd, ?_⟩
    rw [linearIndependent_iff_notMem_span]
    intro ⟨s, hs⟩ hmem
    have hsS : s ∈ S := Multiset.mem_toFinset.mp hs
    have himg : (Subtype.val '' (Set.univ \ {(⟨s, hs⟩ : S.toFinset)})) =
        ((S.erase s).toFinset : Set (Fin k → ZMod 2)) := by
      ext x
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff,
        Subtype.exists, Subtype.mk.injEq, exists_and_right, exists_eq_right, Finset.mem_coe,
        Multiset.mem_toFinset]
      constructor
      · rintro ⟨hxS, hne⟩
        exact (Multiset.mem_erase_of_ne hne).mpr hxS
      · intro hxE
        have hne : x ≠ s := by
          intro hxeq
          subst hxeq
          have hc1 : Multiset.count x S ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd x
          have hpos : 0 < Multiset.count x (S.erase x) := Multiset.count_pos.mpr hxE
          rw [Multiset.count_erase_self] at hpos
          omega
        exact ⟨Multiset.mem_of_mem_erase hxE, hne⟩
    rw [himg] at hmem
    have hspan_eq :
        Submodule.span (ZMod 2) ((S.erase s).toFinset : Set (Fin k → ZMod 2)) =
          Submodule.span (ZMod 2) (S.toFinset : Set (Fin k → ZMod 2)) := by
      refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
      · intro x hx
        simp only [Finset.mem_coe, Multiset.mem_toFinset] at hx ⊢
        exact Multiset.mem_of_mem_erase hx
      · intro x hx
        simp only [Finset.mem_coe, Multiset.mem_toFinset] at hx
        by_cases hxs : x = s
        · exact hxs ▸ hmem
        · exact Submodule.subset_span (by simpa [Multiset.mem_erase_of_ne hxs] using hx)
    have hsub : (S.erase s).subsumFinset = S.subsumFinset := by
      rw [← Finset.coe_inj, subsumFinset_coe_eq_span_zmod_two,
        subsumFinset_coe_eq_span_zmod_two, hspan_eq]
    have hlt := (isReduced_iff_card_subsumFinset.mp hS) s hsS
    rw [hsub] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hnd, hli⟩
    rw [isReduced_iff_card_subsumFinset]
    intro s hs
    have hsF : s ∈ S.toFinset := Multiset.mem_toFinset.mpr hs
    have hnot : s ∉ Submodule.span (ZMod 2)
        (Subtype.val '' (Set.univ \ {(⟨s, hsF⟩ : S.toFinset)})) :=
      linearIndependent_iff_notMem_span.mp hli ⟨s, hsF⟩
    have himg : (Subtype.val '' (Set.univ \ {(⟨s, hsF⟩ : S.toFinset)})) =
        ((S.erase s).toFinset : Set (Fin k → ZMod 2)) := by
      ext x
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff,
        Subtype.exists, Subtype.mk.injEq, exists_and_right, exists_eq_right, Finset.mem_coe,
        Multiset.mem_toFinset]
      constructor
      · rintro ⟨hxS, hne⟩
        exact (Multiset.mem_erase_of_ne hne).mpr hxS
      · intro hxE
        have hne : x ≠ s := by
          intro hxeq
          subst hxeq
          have hc1 : Multiset.count x S ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd x
          have hpos : 0 < Multiset.count x (S.erase x) := Multiset.count_pos.mpr hxE
          rw [Multiset.count_erase_self] at hpos
          omega
        exact ⟨Multiset.mem_of_mem_erase hxE, hne⟩
    rw [himg] at hnot
    have hs_in : s ∈ S.subsumFinset := by
      rw [Multiset.mem_subsumFinset]
      exact ⟨{s}, Multiset.singleton_le.mpr hs, Multiset.sum_singleton s⟩
    have hs_not : s ∉ (S.erase s).subsumFinset := by
      intro hmem
      have hmem' : s ∈ ((S.erase s).subsumFinset : Set (Fin k → ZMod 2)) := hmem
      rw [subsumFinset_coe_eq_span_zmod_two] at hmem'
      exact hnot hmem'
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Multiset.subsumFinset_mono (Multiset.erase_le s S),
        fun heq ↦ hs_not (heq ▸ hs_in)⟩)

/-- Observation `obs:reduced` (vii) (`itm:reduced-p-2`): $h_2(k) = k$. -/
theorem hp_two (k : ℕ) : hp 2 k = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply le_antisymm
  · refine hp_le_of_forall fun S hS ↦ ?_
    obtain ⟨hnd, hli⟩ := (isReduced_zmod_two_iff S).mp hS
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd] at h1
    exact h1
  · have h := hp_ge_mul_pred 2 k
    simpa using h

/-- If a vector space `V` over $\mathbb{Z}_p$ is linearly equivalent to $\mathbb{Z}_p^r$, then
every reduced multiset in `V` has cardinality at most $h_p(r)$. -/
theorem IsReduced.card_le_hp_of_linearEquiv {p r : ℕ} [NeZero p]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (e : V ≃ₗ[ZMod p] (Fin r → ZMod p)) {S : Multiset V} (hS : IsReduced S) :
    S.card ≤ hp p r := by
  have hmap : IsReduced (S.map e) := hS.map_linearMap_of_injective e.toLinearMap e.injective
  simpa using hmap.card_le_hp

/-- For prime `p`, every reduced multiset in a finite-dimensional $\mathbb{F}_p$-vector space
`V` has cardinality at most $h_p(\dim V)$. -/
theorem IsReduced.card_le_hp_of_finiteDimensional {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    {S : Multiset V} (hS : IsReduced S) :
    S.card ≤ hp p (Module.finrank (ZMod p) V) :=
  hS.card_le_hp_of_linearEquiv (Module.finBasis (ZMod p) V).equivFun

private lemma map_pmap_subtype {α : Type*} {p : α → Prop} (S : Multiset α)
    (hS : ∀ a ∈ S, p a) :
    (S.pmap (fun a ha ↦ (⟨a, ha⟩ : Subtype p)) hS).map Subtype.val = S := by
  induction S using Multiset.induction with
  | empty => rfl
  | cons a S ih =>
    simp only [Multiset.pmap_cons, Multiset.map_cons]
    congr 1
    exact ih fun b hb ↦ hS b (Multiset.mem_cons_of_mem hb)

/-- For prime `p`, every reduced multiset `S` contained in a subspace `W` of $\mathbb{Z}_p^k$
has cardinality at most $h_p(\dim W)$. -/
theorem IsReduced.card_le_hp_finrank {p k : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin k → ZMod p)} {S : Multiset (Fin k → ZMod p)}
    (hS : IsReduced S) (hSW : ∀ s ∈ S, s ∈ W) :
    S.card ≤ hp p (Module.finrank (ZMod p) W) := by
  let S' : Multiset W := S.pmap (fun s hs ↦ (⟨s, hs⟩ : W)) hSW
  have hmap : S'.map W.subtype.toAddMonoidHom = S := map_pmap_subtype S hSW
  have hS'red : IsReduced S' := by
    rw [← isReduced_map_iff_of_injective W.subtype.toAddMonoidHom Subtype.val_injective, hmap]
    exact hS
  have hle := hS'red.card_le_hp_of_finiteDimensional (p := p)
  rwa [Multiset.card_pmap] at hle

end ReducedObservations

section MatroidPacking

/-- Theorem `thm:matroid` (Edmonds' Matroid Packing Theorem): a finite matroid `M` contains `t`
pairwise disjoint bases if and only if every `X ⊆ M.E` satisfies
`t * (M.rank - M.rk X) ≤ (M.E \ X).ncard`. -/
theorem edmonds_matroid_packing {α : Type*} (M : Matroid α) [M.Finite] (t : ℕ) :
    (∃ Bs : Fin t → Set α, (∀ i, M.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs)) ↔
      ∀ X ⊆ M.E, t * (M.rank - M.rk X) ≤ (M.E \ X).ncard :=
  M.exists_pairwiseDisjoint_isBase_iff t

private lemma exists_fin_map_eq {U : Type*} (S : Multiset U) :
    ∃ val : Fin S.card → U, Finset.univ.val.map val = S := by
  induction S using Quot.inductionOn with
  | h L =>
    refine ⟨L.get, ?_⟩
    change (List.finRange L.length : Multiset (Fin L.length)).map L.get = (L : Multiset U)
    rw [Multiset.map_coe, List.map_get_finRange]

private lemma exists_embedding_of_map_le {α β U : Type*} [Fintype α] [Fintype β]
    (f : α → U) (val : β → U)
    (hle : Finset.univ.val.map f ≤ Finset.univ.val.map val) :
    ∃ σ : α ↪ β, ∀ a, val (σ a) = f a := by
  classical
  have hcard : ∀ u : U,
      Fintype.card {a : α // f a = u} ≤ Fintype.card {b : β // val b = u} := by
    intro u
    have h1 := Multiset.le_iff_count.mp hle u
    have hc1 : Fintype.card {a : α // f a = u} = Multiset.count u (Finset.univ.val.map f) := by
      rw [Fintype.card_subtype, Multiset.count_map]
      simp [Finset.card_def, eq_comm]
    have hc2 : Fintype.card {b : β // val b = u} = Multiset.count u (Finset.univ.val.map val) := by
      rw [Fintype.card_subtype, Multiset.count_map]
      simp [Finset.card_def, eq_comm]
    omega
  let emb : ∀ u : U, {a : α // f a = u} ↪ {b : β // val b = u} :=
    fun u ↦ Classical.choice (Function.Embedding.nonempty_of_card_le (hcard u))
  refine ⟨⟨fun a ↦ (emb (f a) ⟨a, rfl⟩).1, ?_⟩, fun a ↦ (emb (f a) ⟨a, rfl⟩).2⟩
  intro a₁ a₂ h
  dsimp only at h
  have hfa : f a₁ = f a₂ := by
    have h1 := (emb (f a₁) ⟨a₁, rfl⟩).2
    have h2 := (emb (f a₂) ⟨a₂, rfl⟩).2
    rw [h] at h1
    exact h1.symm.trans h2
  have heq_val : ∀ (u v : U) (hv : f a₂ = v) (huv : u = v),
      (emb u ⟨a₂, hv.trans huv.symm⟩).1 = (emb v ⟨a₂, hv⟩).1 := by
    rintro u _ hv rfl; rfl
  have hsub : (emb (f a₁) ⟨a₁, rfl⟩ : {b : β // val b = f a₁}) =
      emb (f a₁) ⟨a₂, hfa.symm⟩ := by
    apply Subtype.ext
    rw [heq_val (f a₁) (f a₂) rfl hfa]
    exact h
  have hinj := (emb (f a₁)).injective hsub
  exact congrArg Subtype.val hinj

private lemma bind_univ_map_eq_map_prod {α β γ : Type*} [Fintype α] [Fintype β]
    (f : α → β → γ) :
    (Finset.univ.val.bind fun a ↦ Finset.univ.val.map (f a)) =
      Finset.univ.val.map (fun p : α × β ↦ f p.1 p.2) := by
  classical
  rw [Multiset.ext]
  intro c
  simp only [Multiset.count_bind, Multiset.count_map]
  have h1 : (Finset.univ.val.map fun a : α ↦
      Multiset.card (Multiset.filter (fun b : β ↦ c = f a b) Finset.univ.val)).sum =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ c = f a b).card := by
    rfl
  rw [h1]
  have h2 : Multiset.card (Multiset.filter (fun p : α × β ↦ c = f p.1 p.2) Finset.univ.val) =
      (Finset.univ.filter fun p : α × β ↦ c = f p.1 p.2).card := rfl
  rw [h2]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  congr 1
  ext a
  rw [Finset.card_filter]

private lemma isMatroidRankOn_finrank_span {K U : Type*} [Field K] [AddCommGroup U]
    [Module K U] [FiniteDimensional K U] {n : ℕ} (val : Fin n → U) :
    Matroid.IsMatroidRankOn (Set.univ : Set (Fin n))
      (fun X ↦ Module.finrank K (Submodule.span K (val '' X))) := by
  refine ⟨by simp, fun X _ e _ ↦ ⟨?_, ?_⟩, fun X _ Y _ ↦ ?_⟩
  · exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Set.subset_insert e X)))
  · dsimp only
    rw [Set.image_insert_eq, Submodule.span_insert]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K {val e}) (Submodule.span K (val '' X))
    have h1 : Module.finrank K (Submodule.span K {val e}) ≤ 1 := by
      by_cases hv : val e = 0
      · rw [hv, Submodule.span_zero_singleton, finrank_bot]
        exact zero_le_one
      · rw [finrank_span_singleton hv]
    omega
  · dsimp only
    let A : Submodule K U := Submodule.span K (val '' X)
    let B : Submodule K U := Submodule.span K (val '' Y)
    have hunion : Submodule.span K (val '' (X ∪ Y)) = A ⊔ B := by
      rw [Set.image_union, Submodule.span_union]
    have hinter : Submodule.span K (val '' (X ∩ Y)) ≤ A ⊓ B := by
      refine le_inf ?_ ?_
      · exact Submodule.span_mono (Set.image_mono Set.inter_subset_left)
      · exact Submodule.span_mono (Set.image_mono Set.inter_subset_right)
    have hle : Module.finrank K (Submodule.span K (val '' (X ∩ Y))) ≤
        Module.finrank K (↥(A ⊓ B)) := Submodule.finrank_mono hinter
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
    change Module.finrank K (Submodule.span K (val '' (X ∩ Y))) +
      Module.finrank K (Submodule.span K (val '' (X ∪ Y))) ≤
        Module.finrank K A + Module.finrank K B
    rw [hunion]
    omega

private lemma linearIndependent_iff_finrank_span_eq_card {K U ι : Type*} [Field K]
    [AddCommGroup U] [Module K U] [Fintype ι] (v : ι → U) :
    LinearIndependent K v ↔
      Module.finrank K (Submodule.span K (Set.range v)) = Fintype.card ι := by
  constructor
  · intro hli
    exact finrank_span_eq_card hli
  · intro hcard
    let W := Submodule.span K (Set.range v)
    let v' : ι → W := fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hspan : ⊤ ≤ Submodule.span K (Set.range v') := by
      intro x _
      have hx : x.1 ∈ Submodule.span K (Set.range v) := x.2
      have hmap : Submodule.map W.subtype (Submodule.span K (Set.range v')) = W := by
        rw [Submodule.map_span]
        have hrg : W.subtype '' Set.range v' = Set.range v := by
          ext u; simp [v']
        rw [hrg]
      have hx' : x.1 ∈ Submodule.map W.subtype (Submodule.span K (Set.range v')) :=
        hmap.symm ▸ hx
      obtain ⟨y, hy, hyx⟩ := hx'
      have : y = x := Subtype.ext hyx
      rwa [← this]
    have hli' : LinearIndependent K v' :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard.symm
    exact hli'.map' W.subtype (Submodule.ker_subtype W)

/-- Corollary `cor:matroid`: a full-rank multiset `S` in a finite-dimensional vector space `U`
contains `t` pairwise disjoint bases of `U` if and only if every submultiset `T ≤ S` satisfies
`t * (dim U - rank(T)) ≤ |S| - |T|`. -/
theorem multiset_exists_disjoint_bases_iff
    {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [DecidableEq U]
    {S : Multiset U} (hfull : Submodule.span K (S.toFinset : Set U) = ⊤) (t : ℕ) :
    (∃ B : Fin t → Module.Basis (Fin (Module.finrank K U)) K U,
      (Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B i)) ≤ S) ↔
    ∀ T ≤ S,
      t * (Module.finrank K U - Module.finrank K (Submodule.span K (T.toFinset : Set U))) ≤
        S.card - T.card := by
  classical
  obtain ⟨val, hval⟩ := exists_fin_map_eq S
  let g : Set (Fin S.card) → ℕ := fun X ↦ Module.finrank K (Submodule.span K (val '' X))
  have hg : Matroid.IsMatroidRankOn (Set.univ : Set (Fin S.card)) g :=
    isMatroidRankOn_finrank_span val
  let M : Matroid (Fin S.card) := Matroid.ofSubmodularRank Set.finite_univ g hg
  have hrange : Set.range val = (S.toFinset : Set U) := by
    ext u
    simp only [Set.mem_range, Finset.mem_coe, Multiset.mem_toFinset, ← hval,
      Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  have hMrank : M.rank = Module.finrank K U := by
    rw [Matroid.ofSubmodularRank_rank_eq]
    dsimp only [g]
    rw [Set.image_univ, hrange, hfull, finrank_top]
  have hbase_iff : ∀ B : Set (Fin S.card),
      M.IsBase B ↔
        LinearIndependent K (fun i : B ↦ val i.1) ∧ B.ncard = Module.finrank K U := by
    intro B
    have h1 : M.IsBase B ↔ M.Indep B ∧ B.ncard = M.rank := by
      constructor
      · intro hB
        exact ⟨hB.indep, hB.ncard_eq_rank⟩
      · rintro ⟨hBi, hBcard⟩
        rw [Matroid.isBase_iff_maximal_indep]
        refine ⟨hBi, fun Y hYi hBY ↦ ?_⟩
        have hYle : Y.ncard ≤ B.ncard := by
          rw [hBcard, ← hYi.rk_eq_ncard]
          exact M.rk_le_rank Y
        have hYeq : B = Y := Set.eq_of_subset_of_ncard_le hBY hYle (Set.toFinite Y)
        exact hYeq.symm.subset
    rw [h1, hMrank, Matroid.ofSubmodularRank_indep_iff, and_iff_right (Set.subset_univ B)]
    have hrgB : Set.range (fun i : B ↦ val i.1) = val '' B := by
      ext u; simp
    have hcardB : Fintype.card B = B.ncard := by
      rw [Set.ncard_eq_toFinset_card' B, ← Set.toFinset_card B]
    rw [linearIndependent_iff_finrank_span_eq_card, hrgB, hcardB]
  have hlhs :
      (∃ B : Fin t → Module.Basis (Fin (Module.finrank K U)) K U,
        (Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B i)) ≤ S) ↔
      (∃ Bs : Fin t → Set (Fin S.card),
        (∀ i, M.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs)) := by
    constructor
    · rintro ⟨B, hBle⟩
      have hbind := bind_univ_map_eq_map_prod (fun i j ↦ B i j)
      rw [hbind, ← hval] at hBle
      obtain ⟨σ, hσ⟩ := exists_embedding_of_map_le
        (fun p : Fin t × Fin (Module.finrank K U) ↦ B p.1 p.2) val hBle
      refine ⟨fun i ↦ Set.range (fun j ↦ σ (i, j)), fun i ↦ ?_, ?_⟩
      · rw [hbase_iff]
        let e : Fin (Module.finrank K U) ≃ Set.range (fun j ↦ σ (i, j)) :=
          Equiv.ofBijective (fun j ↦ ⟨σ (i, j), ⟨j, rfl⟩⟩)
            ⟨fun j₁ j₂ h ↦ by
              have h' := σ.injective (congrArg Subtype.val h)
              exact congrArg Prod.snd h',
             fun ⟨x, j, hj⟩ ↦ ⟨j, Subtype.ext hj⟩⟩
        have hli : LinearIndependent K (fun x : Set.range (fun j ↦ σ (i, j)) ↦ val x.1) := by
          have hcomp :
              (fun x : Set.range (fun j ↦ σ (i, j)) ↦ val x.1) ∘ e = B i := by
            ext j; exact hσ (i, j)
          exact (linearIndependent_equiv' e hcomp).mp (B i).linearIndependent
        have hcard : (Set.range (fun j ↦ σ (i, j))).ncard = Module.finrank K U := by
          rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Fintype.card_congr e,
            Fintype.card_fin]
        exact ⟨hli, hcard⟩
      · intro i₁ i₂ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        rintro x ⟨j₁, rfl⟩ ⟨j₂, hj₂⟩
        have hpair := σ.injective hj₂
        exact hne (congrArg Prod.fst hpair).symm
    · rintro ⟨Bs, hBs, hdisj⟩
      have hcard_i : ∀ i, Fintype.card (Bs i) = Module.finrank K U := fun i ↦ by
        have hnc := ((hbase_iff (Bs i)).mp (hBs i)).2
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hnc
        exact hnc
      let e : ∀ i, Fin (Module.finrank K U) ≃ Bs i :=
        fun i ↦ (Fintype.equivFinOfCardEq (hcard_i i)).symm
      have hli_i : ∀ i, LinearIndependent K (fun j ↦ val (e i j).1) := fun i ↦
        ((hbase_iff (Bs i)).mp (hBs i)).1.comp (e i) (e i).injective
      have hsp_i : ∀ i, ⊤ ≤ Submodule.span K (Set.range fun j ↦ val (e i j).1) := fun i ↦ by
        have hfr : Module.finrank K (Submodule.span K (Set.range fun j ↦ val (e i j).1)) =
            Module.finrank K U := by
          rw [finrank_span_eq_card (hli_i i), Fintype.card_fin]
        exact (Submodule.eq_top_of_finrank_eq hfr).ge
      let B : Fin t → Module.Basis (Fin (Module.finrank K U)) K U := fun i ↦
        Module.Basis.mk (hli_i i) (hsp_i i)
      refine ⟨B, ?_⟩
      have hbind := bind_univ_map_eq_map_prod (fun i j ↦ B i j)
      rw [hbind, ← hval]
      let ι : Fin t × Fin (Module.finrank K U) → Fin S.card := fun p ↦ (e p.1 p.2).1
      have hι_inj : Function.Injective ι := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have hi : i₁ = i₂ := by
          by_contra hne
          have hd := hdisj hne
          have hm1 : (e i₁ j₁).1 ∈ Bs i₁ := (e i₁ j₁).2
          have hm2 : (e i₂ j₂).1 ∈ Bs i₂ := (e i₂ j₂).2
          dsimp only [ι] at h
          rw [← h] at hm2
          exact Set.disjoint_left.mp hd hm1 hm2
        subst hi
        have hj : j₁ = j₂ := (e i₁).injective (Subtype.ext h)
        exact Prod.ext rfl hj
      have hBval : (fun p : Fin t × Fin (Module.finrank K U) ↦ B p.1 p.2) = val ∘ ι := by
        ext ⟨i, j⟩
        simp [B, ι]
      rw [hBval, ← Multiset.map_map]
      refine Multiset.map_le_map ?_
      rw [Multiset.le_iff_count]
      intro x
      have hnd : (Finset.univ.val.map ι).Nodup :=
        Finset.univ.nodup.map hι_inj
      have hle1 : Multiset.count x (Finset.univ.val.map ι) ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hnd x
      have h1 : Multiset.count x (Finset.univ : Finset (Fin S.card)).val = 1 :=
        Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x)
      omega
  have hrhs :
      (∀ X ⊆ M.E, t * (M.rank - M.rk X) ≤ (M.E \ X).ncard) ↔
      ∀ T ≤ S,
        t * (Module.finrank K U - Module.finrank K (Submodule.span K (T.toFinset : Set U))) ≤
          S.card - T.card := by
    constructor
    · intro h T hTS
      rw [← hval] at hTS
      obtain ⟨R, hRle, hRmap⟩ := exists_le_of_le_map' val hTS
      have hRnd : R.Nodup := Multiset.nodup_of_le hRle Finset.univ.nodup
      let Xf : Finset (Fin S.card) := ⟨R, hRnd⟩
      let X : Set (Fin S.card) := (Xf : Set (Fin S.card))
      have hX := h X (Set.subset_univ X)
      rw [hMrank, Matroid.ofSubmodularRank_rk_eq (Set.subset_univ X),
        Matroid.ofSubmodularRank_ground] at hX
      have himg : val '' X = (T.toFinset : Set U) := by
        ext u
        simp only [Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset, ← hRmap,
          Multiset.mem_map]
        rfl
      have hTcard : T.card = Xf.card := by
        rw [← hRmap, Multiset.card_map]; rfl
      have hdiff : (Set.univ \ X).ncard = S.card - T.card := by
        have hc : (Set.univ \ X) = ((Xfᶜ : Finset (Fin S.card)) : Set (Fin S.card)) := by
          ext i; simp [X]
        rw [hc, Set.ncard_coe_finset, Finset.card_compl, Fintype.card_fin, hTcard]
      dsimp only [g] at hX
      rw [himg, hdiff] at hX
      exact hX
    · intro h X _
      let Xf : Finset (Fin S.card) := X.toFinset
      let T : Multiset U := Xf.val.map val
      have hTS : T ≤ S := by
        rw [← hval]
        refine Multiset.map_le_map ?_
        exact Finset.val_le_iff.mpr (Finset.subset_univ Xf)
      have hT := h T hTS
      have himg : (T.toFinset : Set U) = val '' X := by
        ext u
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Set.mem_image, T, Multiset.mem_map,
          Finset.mem_val, Xf, Set.mem_toFinset]
      have hdiff : (M.E \ X).ncard = S.card - T.card := by
        rw [Matroid.ofSubmodularRank_ground]
        have hc : (Set.univ \ X) = ((Xfᶜ : Finset (Fin S.card)) : Set (Fin S.card)) := by
          ext i; simp [Xf]
        rw [hc, Set.ncard_coe_finset, Finset.card_compl, Fintype.card_fin]
        simp [T]
      rw [hMrank, Matroid.ofSubmodularRank_rk_eq (Set.subset_univ X), hdiff]
      dsimp only [g]
      rw [← himg]
      exact hT
  exact hlhs.trans ((edmonds_matroid_packing M t).trans hrhs)

end MatroidPacking

section AdditiveBase

private lemma isAdditiveBasis_iff_subsumFinset_eq_univ {A : Type*} [AddCommMonoid A]
    [Fintype A] [DecidableEq A] (S : Multiset A) :
    Additive.IsAdditiveBasis S ↔ S.subsumFinset = Finset.univ := by
  rw [Additive.isAdditiveBasis_iff, Finset.eq_univ_iff_forall]
  simp only [Multiset.mem_subsumFinset]

/-- Case-1 boundary counterexample to `thm:additive-base` (`zero-cycle4.tex:317-319`):
at $p = 3$, $k = 1$, $\ell = 1$, the stated bound $\ell \ge (p - 1)\log_2 k + (p - 2)$ holds,
yet there is a single basis of $\mathbb{Z}_3^1$ whose subset sums do not cover $\mathbb{Z}_3^1$. -/
theorem additive_base_counterexample_k_one :
    (3 - 1 : ℝ) * Real.logb 2 1 + (3 - 2 : ℝ) ≤ ((1 : ℕ) : ℝ) ∧
      ∃ B : Fin 1 → Module.Basis (Fin 1) (ZMod 3) (Fin 1 → ZMod 3),
        (Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B i)).subsumFinset ≠ Finset.univ := by
  refine ⟨by norm_num [Real.logb_one], ?_⟩
  have hnot := Additive.not_hasAdditiveBasisProperty_three_one_one
  rw [Additive.hasAdditiveBasisProperty_def] at hnot
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  exact ⟨B, fun heq ↦ hB ((isAdditiveBasis_iff_subsumFinset_eq_univ _).mpr heq)⟩

/-- Sharp repair of `thm:additive-base` for $k \ge 2$: if $p$ is prime, $k \ge 2$, and
$\ell \ge (p - 1)\log_2 k + (p - 2)$, then the multiset union of any $\ell$ bases of
$\mathbb{Z}_p^k$ has full subset-sum set $\mathbb{Z}_p^k$. -/
theorem additive_base_of_two_le {p k l : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (hl : (p - 1 : ℝ) * Real.logb 2 k + (p - 2 : ℝ) ≤ (l : ℝ))
    (B : Fin l → Module.Basis (Fin k) (ZMod p) (Fin k → ZMod p)) :
    (Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B i)).subsumFinset = Finset.univ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_pos : (0 : ℝ) < (p - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogk_pos : (0 : ℝ) < Real.log (k : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlog_lt : Real.log (k : ℝ) < Real.logb 2 (k : ℝ) := by
    rw [Real.logb, lt_div_iff₀ hlog2_pos]
    nlinarith
  have hmul_lt : (p - 1 : ℝ) * Real.log (k : ℝ) < (p - 1 : ℝ) * Real.logb 2 (k : ℝ) :=
    mul_lt_mul_of_pos_left hlog_lt hp1_pos
  have hfloor_le : (Nat.floor ((p - 1 : ℝ) * Real.log (k : ℝ)) : ℝ) ≤
      (p - 1 : ℝ) * Real.log (k : ℝ) :=
    Nat.floor_le (mul_nonneg (le_of_lt hp1_pos) (le_of_lt hlogk_pos))
  have hp2_cast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub hp2
  have hnat_lt : ((Nat.floor ((p - 1 : ℝ) * Real.log (k : ℝ)) + (p - 2) : ℕ) : ℝ) < (l : ℝ) := by
    push_cast
    rw [hp2_cast]
    linarith
  have hnat_lt' : Nat.floor ((p - 1 : ℝ) * Real.log (k : ℝ)) + (p - 2) < l := by
    exact_mod_cast hnat_lt
  have hnat_le : Nat.floor ((p - 1 : ℝ) * Real.log (k : ℝ)) + (p - 1) ≤ l := by omega
  have hnum : Additive.additiveBasisNum p k ≤ l :=
    (Additive.additiveBasisNum_le_alm_nat (by omega)).trans hnat_le
  exact (isAdditiveBasis_iff_subsumFinset_eq_univ _).mp
    (Additive.isAdditiveBasis_of_basis_family B hnum)

/-- Sharp repair of `thm:additive-base` for all $k \ge 1$: if $p$ is prime, $k \ge 1$, and
$\ell \ge (p - 1)\log_2 k + (p - 1)$, then the multiset union of any $\ell$ bases of
$\mathbb{Z}_p^k$ has full subset-sum set $\mathbb{Z}_p^k$. -/
theorem additive_base_of_one_le {p k l : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hl : (p - 1 : ℝ) * Real.logb 2 k + (p - 1 : ℝ) ≤ (l : ℝ))
    (B : Fin l → Module.Basis (Fin k) (ZMod p) (Fin k → ZMod p)) :
    (Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B i)).subsumFinset = Finset.univ := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1_nonneg : (0 : ℝ) ≤ (p - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogk_nonneg : (0 : ℝ) ≤ Real.log (k : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hk
  have hlog_le : Real.log (k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  have hmul_le : (p - 1 : ℝ) * Real.log (k : ℝ) ≤ (p - 1 : ℝ) * Real.logb 2 (k : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_le hp1_nonneg
  have hfloor_le : (Nat.floor ((p - 1 : ℝ) * Real.log (k : ℝ)) : ℝ) ≤
      (p - 1 : ℝ) * Real.log (k : ℝ) :=
    Nat.floor_le (mul_nonneg hp1_nonneg hlogk_nonneg)
  have hp1_le : 1 ≤ p := by omega
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp1_le, Nat.cast_one]
  have hnat_le_real :
      ((Nat.floor ((p - 1 : ℝ) * Real.log (k : ℝ)) + (p - 1) : ℕ) : ℝ) ≤ (l : ℝ) := by
    push_cast
    rw [hp1_cast]
    linarith
  have hnat_le : Nat.floor ((p - 1 : ℝ) * Real.log (k : ℝ)) + (p - 1) ≤ l := by
    exact_mod_cast hnat_le_real
  have hnum : Additive.additiveBasisNum p k ≤ l :=
    (Additive.additiveBasisNum_le_alm_nat hk).trans hnat_le
  exact (isAdditiveBasis_iff_subsumFinset_eq_univ _).mp
    (Additive.isAdditiveBasis_of_basis_family B hnum)

end AdditiveBase

section ReducedUpperBound

/-- Theorem `thm:reduced-upper`: for every prime $p$ and integer $k \ge 1$,
$h_p(k) \le (p - 1)(\log_2 k + 1)k$. -/
theorem hp_le_upper {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    (hp p k : ℝ) ≤ (p - 1 : ℝ) * (Real.logb 2 k + 1) * k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp1_nonneg : (0 : ℝ) ≤ (p - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [hp_one p, Nat.cast_sub (by omega : 1 ≤ p)]
      simp
    have hk_ge2 : 2 ≤ k := hk2
    let L : ℝ := (p - 1 : ℝ) * (Real.logb 2 k + 1)
    let t : ℕ := Nat.floor L
    have hlogk_nonneg : (0 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast hk
    have hL_nonneg : (0 : ℝ) ≤ L := by
      dsimp [L]
      nlinarith
    by_contra hgt
    push Not at hgt
    obtain ⟨T, hTred, hTcard⟩ := exists_reduced_card_eq_hp p k
    have hTgt : L * (k : ℝ) < (T.card : ℝ) := by
      rw [hTcard]; exact hgt
    have hsub_bound : ∀ S' ≤ T,
        let r := Module.finrank (ZMod p)
          (Submodule.span (ZMod p) (S'.toFinset : Set (Fin k → ZMod p)))
        r < k → (S'.card : ℝ) ≤ L * (r : ℝ) := by
      intro S' hS'le r hrk
      have hS'red : IsReduced S' := hTred.mono hS'le
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · have hWbot : Submodule.span (ZMod p) (S'.toFinset : Set (Fin k → ZMod p)) = ⊥ :=
          Submodule.finrank_eq_zero.mp hr0
        have hS'zero : S' = 0 := by
          by_contra hne
          obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero hne
          have hs0 : s = 0 := by
            have hmem : s ∈ Submodule.span (ZMod p) (S'.toFinset : Set (Fin k → ZMod p)) :=
              Submodule.subset_span (Multiset.mem_toFinset.mpr hs)
            rw [hWbot, Submodule.mem_bot] at hmem
            exact hmem
          exact hS'red.zero_notMem (hs0 ▸ hs)
        simp [hS'zero, hr0]
      · have hle_hp : S'.card ≤ hp p r :=
          hS'red.card_le_hp_finrank fun s hs ↦
            Submodule.subset_span (Multiset.mem_toFinset.mpr hs)
        have hih := ih r hrk hrpos
        have hlog_le : Real.logb 2 (r : ℝ) ≤ Real.logb 2 (k : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hrpos)
            (by exact_mod_cast le_of_lt hrk)
        have hcard_real : (S'.card : ℝ) ≤ (hp p r : ℝ) := by exact_mod_cast hle_hp
        have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hL_ge : (p - 1 : ℝ) * (Real.logb 2 (r : ℝ) + 1) ≤ L := by
          dsimp [L]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right hL_ge hr_nonneg
        linarith
    have hfull : Submodule.span (ZMod p) (T.toFinset : Set (Fin k → ZMod p)) = ⊤ := by
      by_contra hne
      have hrlt : Module.finrank (ZMod p)
          (Submodule.span (ZMod p) (T.toFinset : Set (Fin k → ZMod p))) < k := by
        have h := Submodule.finrank_lt hne
        rwa [Module.finrank_fin_fun] at h
      have hb := hsub_bound T le_rfl hrlt
      have hrle : (Module.finrank (ZMod p)
          (Submodule.span (ZMod p) (T.toFinset : Set (Fin k → ZMod p))) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_of_lt hrlt
      nlinarith
    have hpack_cond : ∀ S' ≤ T,
        t * (Module.finrank (ZMod p) (Fin k → ZMod p) -
          Module.finrank (ZMod p)
            (Submodule.span (ZMod p) (S'.toFinset : Set (Fin k → ZMod p)))) ≤
          T.card - S'.card := by
      intro S' hS'le
      rw [Module.finrank_fin_fun]
      set r := Module.finrank (ZMod p)
        (Submodule.span (ZMod p) (S'.toFinset : Set (Fin k → ZMod p)))
      have hrle_k : r ≤ k := by
        have h := Submodule.finrank_le
          (Submodule.span (ZMod p) (S'.toFinset : Set (Fin k → ZMod p)))
        rwa [Module.finrank_fin_fun] at h
      rcases eq_or_lt_of_le hrle_k with hrk | hrlt
      · simp [hrk]
      · have hb := hsub_bound S' hS'le hrlt
        have ht_le : (t : ℝ) ≤ L := Nat.floor_le hL_nonneg
        have hcard_le : S'.card ≤ T.card := Multiset.card_le_card hS'le
        have hsub_real :
            ((t * (k - r) : ℕ) : ℝ) < ((T.card - S'.card : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub hrle_k, Nat.cast_sub hcard_le]
          have hkr_nonneg : (0 : ℝ) ≤ (k : ℝ) - (r : ℝ) := by
            have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrle_k
            linarith
          have h1 : (t : ℝ) * ((k : ℝ) - (r : ℝ)) ≤ L * ((k : ℝ) - (r : ℝ)) :=
            mul_le_mul_of_nonneg_right ht_le hkr_nonneg
          linarith
        exact le_of_lt (by exact_mod_cast hsub_real)
    obtain ⟨B, hBle⟩ := (multiset_exists_disjoint_bases_iff hfull t).mpr hpack_cond
    let efin : Fin k ≃ Fin (Module.finrank (ZMod p) (Fin k → ZMod p)) :=
      finCongr (Module.finrank_fin_fun (ZMod p)).symm
    let B' : Fin t → Module.Basis (Fin k) (ZMod p) (Fin k → ZMod p) :=
      fun i ↦ (B i).reindex efin.symm
    let S : Multiset (Fin k → ZMod p) :=
      Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B' i)
    have hS_eq : S = Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B i) := by
      dsimp only [S]
      congr 1
      funext i
      have hmap : ∀ j : Fin k, B' i j = B i (efin j) := fun j ↦ by
        simp [B', Module.Basis.reindex_apply]
      have h1 : Finset.univ.val.map (B' i) = (Finset.univ.val.map efin).map (B i) := by
        rw [Multiset.map_map]
        congr 1
        funext j
        exact hmap j
      rw [h1]
      have h2 : Finset.univ.val.map efin = Finset.univ.val := by simp
      rw [h2]
    have hSle : S ≤ T := hS_eq ▸ hBle
    have ht_ge : (p - 1 : ℝ) * Real.logb 2 k + (p - 2 : ℝ) ≤ (t : ℝ) := by
      have hfl := Nat.sub_one_lt_floor L
      dsimp only [L, t] at hfl ⊢
      linarith
    have hSfull : S.subsumFinset = Finset.univ := additive_base_of_two_le hk_ge2 ht_ge B'
    have hScard : S.card = t * k := by
      rw [show S.card = (Finset.univ.val.bind fun i ↦ Finset.univ.val.map (B' i)).card from rfl,
        Multiset.card_bind]
      have hcard_i : (Multiset.card ∘ fun i : Fin t ↦ Finset.univ.val.map (B' i)) = fun _ ↦ k := by
        funext i
        change (Finset.univ.val.map (B' i)).card = k
        rw [Multiset.card_map]
        exact Finset.card_fin k
      rw [hcard_i, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
      simp
    have hScard_lt : S.card < T.card := by
      have hreal : (S.card : ℝ) < (T.card : ℝ) := by
        rw [hScard, Nat.cast_mul]
        have ht_le : (t : ℝ) ≤ L := Nat.floor_le hL_nonneg
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1 : (t : ℝ) * (k : ℝ) ≤ L * (k : ℝ) :=
          mul_le_mul_of_nonneg_right ht_le hk_nonneg
        linarith
      exact_mod_cast hreal
    obtain ⟨D, hTD⟩ := Multiset.le_iff_exists_add.mp hSle
    have hDne : D ≠ 0 := by
      intro hD0
      rw [hD0, add_zero] at hTD
      rw [hTD] at hScard_lt
      exact lt_irrefl _ hScard_lt
    obtain ⟨x, hxD⟩ := Multiset.exists_mem_of_ne_zero hDne
    have hxT : x ∈ T := by
      rw [hTD]; exact Multiset.mem_add.mpr (Or.inr hxD)
    obtain ⟨D', hDD'⟩ := Multiset.exists_cons_of_mem hxD
    have hSleE : S ≤ T.erase x := by
      have hTe : T.erase x = S + D' := by
        have hcons : T = x ::ₘ (S + D') := by rw [hTD, hDD', Multiset.add_cons]
        rw [hcons, Multiset.erase_cons_head]
      rw [hTe]
      exact Multiset.le_add_right S D'
    have hEfull : (T.erase x).subsumFinset = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun y ↦ ?_
      exact Multiset.subsumFinset_mono hSleE (hSfull.symm ▸ Finset.mem_univ y)
    have hTfull : T.subsumFinset = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun y ↦ ?_
      exact Multiset.subsumFinset_mono hSle (hSfull.symm ▸ Finset.mem_univ y)
    have hlt := (isReduced_iff_card_subsumFinset.mp hTred) x hxT
    rw [hEfull, hTfull] at hlt
    exact lt_irrefl _ hlt

end ReducedUpperBound

end

end Papers.arxiv_2306_09033
