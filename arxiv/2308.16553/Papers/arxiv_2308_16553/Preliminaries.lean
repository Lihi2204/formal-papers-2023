module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Meszka, A. Pasotti, M. A. Pellegrini,
   "The seating couple problem in even case", arXiv:2308.16553v1,
   https://arxiv.org/abs/2308.16553v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2308_16553.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessary Conditions and Preliminary Results

This module formalizes in Lean with standard axioms all preliminary necessary conditions,
congruence-class blowup and decomposition reductions, special edge-length realizations, and
concrete examples from Section 2 of Meszka, Pasotti, and Pellegrini, *The seating couple problem
in even case* (`arXiv:2308.16553`):

- Divisor multiplicity upper bound $(2n - d)/2$ for divisors $d \mid 2n$ with $d \nmid n$.
- Parity obstruction showing every perfect matching of $K_{2n}$ has an even number of edges of
  even circular length.
- Congruence-class blowup ($K_{2n} \to K_{2nc}$ via $u \mapsto cu + i$) and decomposition
  ($K_{2nc} \to K_{2n}$ when all circular lengths are multiples of $c$), together with the $K_{20}$
  non-existence example for $\{4^3, 6^7\}$.
- Necessary and sufficient condition $\gcd(x, 2n) \mid n$ for uniform single-length lists
  $\{x^n\}$ on $K_{2n}$, with the explicit $K_{24}$ realization for $\{9^{12}\}$.
- Non-existence of perfect matchings of $K_{2n}$ realizing $\{x, y, n^{n-2}\}$ for
  $1 \le x < y < n$.
- Constructive block realization via $F_x$ and $F_{x, y}$ whenever the total even-length
  multiplicity is even and $a_1 \ge \sum_{j \ge 2} \lfloor (j - 1)/2 \rfloor a_j$, together with
  the explicit $K_{70}$ realization for $\{1^{21}, 2^7, 4, 5^2, 10^4\}$.

## Main declarations

- `Papers.«arxiv-2308.16553».card_filter_dvd_le_of_isPerfectMatching`,
  `Papers.«arxiv-2308.16553».card_filter_dvd_le_of_exists_isPerfectMatching`
- `Papers.«arxiv-2308.16553».even_card_filter_even_of_isPerfectMatching`,
  `Papers.«arxiv-2308.16553».even_sum_even_multiplicity_of_isPerfectMatching`
- `Papers.«arxiv-2308.16553».circDist_mul_add`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_map_mul`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_multiplicity_mul`
- `Papers.«arxiv-2308.16553».exists_isPerfectMatching_of_forall_dvd`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_of_multiplicity_mul`
- `Papers.«arxiv-2308.16553».not_exists_isPerfectMatching_K20_four3_six7`
- `Papers.«arxiv-2308.16553».exists_isPerfectMatching_replicate_iff`,
  `Papers.«arxiv-2308.16553».uniformMatchingK24Nine`,
  `Papers.«arxiv-2308.16553».uniformMatchingK24Nine_spec`
- `Papers.«arxiv-2308.16553».not_exists_isPerfectMatching_pair_add_antipodal`
- `Papers.«arxiv-2308.16553».oddBlockMatching`,
  `Papers.«arxiv-2308.16553».evenPairBlockMatching`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_of_even_and_sum_le_one`,
  `Papers.«arxiv-2308.16553».asymptoticExampleK70_spec`

## Source correspondence

- Proposition 2.3 (`\label{prop:MPP}`, `main.tex` lines 241–252):
  `card_filter_dvd_le_of_isPerfectMatching`, `card_filter_dvd_le_of_exists_isPerfectMatching`.
- Proposition 2.4 (`\label{prop:EvenNumber}`, `main.tex` lines 254–268):
  `even_card_filter_even_of_isPerfectMatching`,
  `even_sum_even_multiplicity_of_isPerfectMatching`.
- Proposition 2.5 (`\label{prop:b}`, `main.tex` lines 273–286):
  `exists_isPerfectMatching_map_mul`, `exists_isPerfectMatching_multiplicity_mul`.
- Proposition 2.6 (`\label{prop:c}`, `main.tex` lines 288–302):
  `exists_isPerfectMatching_of_forall_dvd`, `exists_isPerfectMatching_of_multiplicity_mul`.
- Example 2.7 (`main.tex` lines 306–312):
  `not_exists_isPerfectMatching_K20_four3_six7`.
- Proposition 2.8 (`\label{prop:xn}`, `main.tex` lines 316–329) and Example 2.9 (`main.tex`
  lines 331–340): `exists_isPerfectMatching_replicate_iff`, `uniformMatchingK24Nine`,
  `uniformMatchingK24Nine_spec`.
- Proposition 2.10 (`main.tex` lines 343–355):
  `not_exists_isPerfectMatching_pair_add_antipodal`.
- Proposition 2.11 (`main.tex` lines 359–374) and Example 2.12 (`main.tex` lines 376–383):
  `oddBlockMatching`, `evenPairBlockMatching`,
  `exists_isPerfectMatching_of_even_and_sum_le_one`, `asymptoticExampleK70_spec`.
-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 1. Divisor Multiplicity Bound -/

private theorem dvd_circDist_iff_mod_eq {v d : ℕ} (hdv : d ∣ v) (u w : Fin v) :
    d ∣ circDist u w ↔ u.val % d = w.val % d := by
  have hd_lin : d ∣ v - linearDist u w ↔ d ∣ linearDist u w :=
    Nat.dvd_sub_iff_right (linearDist_lt u w).le hdv
  have hd_min : d ∣ circDist u w ↔ d ∣ linearDist u w := by
    rw [circDist_def]
    rcases min_choice (linearDist u w) (v - linearDist u w) with hmin | hmin
    · rw [hmin]
    · rw [hmin, hd_lin]
  rw [hd_min]
  by_cases hle : u.val ≤ w.val
  · rw [linearDist_eq_sub_of_le hle, ← Nat.modEq_iff_dvd' hle, Nat.ModEq]
  · push Not at hle
    rw [linearDist_comm, linearDist_eq_sub_of_le hle.le, ← Nat.modEq_iff_dvd' hle.le,
      Nat.ModEq, eq_comm]

private theorem card_congrClass_of_mul_eq {v d q : ℕ} (hv : v = d * q) (r : Fin d) :
    ((Finset.univ : Finset (Fin v)).filter fun u ↦ u.val % d = r.val).card = q := by
  have hd : 0 < d := r.pos
  let f : Fin q → Fin v := fun k ↦ ⟨k.val * d + r.val, by have := k.isLt; have := r.isLt; nlinarith⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
    have hval : k₁.val * d + r.val = k₂.val * d + r.val := congrArg Fin.val hk
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (by omega))
  have hset : ((Finset.univ : Finset (Fin v)).filter fun u ↦ u.val % d = r.val) =
      Finset.univ.map ⟨f, hf_inj⟩ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine ⟨fun hu ↦ ?_, ?_⟩
    · have hq_lt : u.val / d < q := (Nat.div_lt_iff_lt_mul hd).mpr (by have := u.isLt; nlinarith)
      refine ⟨⟨u.val / d, hq_lt⟩, Fin.ext ?_⟩
      change (u.val / d) * d + r.val = u.val
      have hdiv := Nat.div_add_mod u.val d; nlinarith
    · rintro ⟨k, rfl⟩
      change (k.val * d + r.val) % d = r.val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  rw [hset, Finset.card_map, Finset.card_fin]

private theorem two_mul_card_edges_in_set_le {v : ℕ}
    {F : (SimpleGraph.completeGraph (Fin v)).Subgraph} (hF : F.IsMatching) (S : Finset (Fin v)) :
    2 * ((Set.toFinite F.edgeSet).toFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S).card ≤ S.card := by
  classical
  let E_S := (Set.toFinite F.edgeSet).toFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S
  let V_S := S.filter fun x ↦ ∃ e ∈ E_S, x ∈ e
  have hle_S : V_S.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ S)
  have hx_verts : ∀ x : {x // x ∈ V_S}, x.1 ∈ F.verts := fun x ↦ by
    rcases (Finset.mem_filter.mp x.2).2 with ⟨e, he, hxe⟩
    have heF : e ∈ F.edgeSet := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he).1
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : F.Adj a b := heF
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact hadj.fst_mem
      · exact hadj.snd_mem
  have hto_eq : ∀ (x : Fin v) (hx : x ∈ F.verts) (e : Sym2 (Fin v)),
      e ∈ F.edgeSet → x ∈ e → (hF.toEdge ⟨x, hx⟩).1 = e := fun x hx e heF hxe ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : F.Adj a b := heF
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact congrArg Subtype.val (hF.toEdge_eq_of_adj hadj)
      · exact (congrArg Subtype.val (hF.toEdge_eq_of_adj hadj.symm)).trans Sym2.eq_swap
  let g : {x // x ∈ V_S} → {e // e ∈ E_S} := fun x ↦
    ⟨(hF.toEdge ⟨x.1, hx_verts x⟩).1, by
      rcases (Finset.mem_filter.mp x.2).2 with ⟨e, he, hxe⟩
      exact (hto_eq x.1 (hx_verts x) e
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he).1) hxe).symm ▸ he⟩
  have hfib : ∀ e : {e // e ∈ E_S},
      (Finset.univ.filter fun x : {x // x ∈ V_S} ↦ g x = e).card = 2 := by
    rintro ⟨e, he⟩
    have he_filt := Finset.mem_filter.mp he
    have heF : e ∈ F.edgeSet := (Set.Finite.mem_toFinset _).mp he_filt.1
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : F.Adj u w := heF
      let u' : {x // x ∈ V_S} := ⟨u, Finset.mem_filter.mpr
        ⟨he_filt.2 u (Sym2.mem_mk_left u w), s(u, w), he, Sym2.mem_mk_left u w⟩⟩
      let w' : {x // x ∈ V_S} := ⟨w, Finset.mem_filter.mpr
        ⟨he_filt.2 w (Sym2.mem_mk_right u w), s(u, w), he, Sym2.mem_mk_right u w⟩⟩
      have hne : u' ≠ w' := fun h ↦ hadj.ne (congrArg Subtype.val h)
      have hset : (Finset.univ.filter fun x : {x // x ∈ V_S} ↦ g x = ⟨s(u, w), he⟩) = {u', w'} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Subtype.mk.injEq, u', w']
        refine ⟨fun hg ↦ ?_, fun hxw ↦ Subtype.ext ?_⟩
        · have hval : (hF.toEdge ⟨x, hx_verts ⟨x, hx⟩⟩).1 = s(u, w) := congrArg Subtype.val hg
          have hto : hF.toEdge ⟨x, hx_verts ⟨x, hx⟩⟩ = ⟨s(u, w), heF⟩ := Subtype.ext hval
          rcases (Set.ext_iff.mp (hF.toEdge_preimage_singleton hadj)
            ⟨x, hx_verts ⟨x, hx⟩⟩).mp hto with h1 | h2
          · exact Or.inl (congrArg Subtype.val h1)
          · exact Or.inr (congrArg Subtype.val h2)
        · change (hF.toEdge ⟨x, hx_verts ⟨x, hx⟩⟩).1 = s(u, w)
          rcases hxw with rfl | rfl
          · exact hto_eq x (hx_verts ⟨x, hx⟩) s(x, w) heF (Sym2.mem_mk_left x w)
          · exact hto_eq x (hx_verts ⟨x, hx⟩) s(u, x) heF (Sym2.mem_mk_right u x)
      rw [hset, Finset.card_pair hne]
  have hcount : V_S.card = 2 * E_S.card := by
    calc
      V_S.card = Fintype.card {x // x ∈ V_S} := (Fintype.card_coe V_S).symm
      _ = ∑ e : {e // e ∈ E_S}, (Finset.univ.filter fun x : {x // x ∈ V_S} ↦ g x = e).card := by
          rw [← Finset.card_univ (α := {x // x ∈ V_S}),
            Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)]
      _ = ∑ _ : {e // e ∈ E_S}, 2 := Finset.sum_congr rfl fun e _ ↦ hfib e
      _ = 2 * E_S.card := by simp [Nat.mul_comm]
  change 2 * E_S.card ≤ S.card; omega

/-- If $F$ is a perfect matching of $K_{2n}$ with circular edge-length multiset $L$, then for
every divisor $d$ of $2n$ that does not divide $n$, the number of multiples of $d$ in $L$ is at
most $(2n - d) / 2$. -/
theorem card_filter_dvd_le_of_isPerfectMatching {n d : ℕ} {L : Multiset ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph}
    (hF : F.IsPerfectMatching) (hL : edgeLengths F = L)
    (hd : d ∣ 2 * n) (hdn : ¬ d ∣ n) :
    (L.filter (d ∣ ·)).card ≤ (2 * n - d) / 2 := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hdn (h0 ▸ dvd_zero d)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hd; omega
  rcases hd with ⟨q, hq_eq⟩
  have hq_odd : Odd q := by
    by_contra hq_ev
    rcases Nat.not_odd_iff_even.mp hq_ev with ⟨k, rfl⟩
    exact hdn ⟨k, by nlinarith⟩
  subst hL
  rw [edgeLengths_def, Multiset.filter_map, Multiset.card_map]
  let E := (Set.toFinite F.edgeSet).toFinset
  let E_d := E.filter (fun e ↦ d ∣ edgeLength e)
  change E_d.card ≤ (2 * n - d) / 2
  let S : Fin d → Finset (Fin (2 * n)) := fun r ↦ Finset.univ.filter fun u ↦ u.val % d = r.val
  let cls : {e // e ∈ E_d} → Fin d := fun e ↦ ⟨(Quot.out e.1).1.val % d, Nat.mod_lt _ hd_pos⟩
  have hcls_mem : ∀ (e : {e // e ∈ E_d}) (x : Fin (2 * n)), x ∈ e.1 → x ∈ S (cls e) := by
    rintro ⟨e, he⟩ x hxe
    change x ∈ e at hxe
    have hdvd : d ∣ edgeLength e := (Finset.mem_filter.mp he).2
    have hout : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    rw [← hout, edgeLength_mk] at hdvd
    have hmod := (dvd_circDist_iff_mod_eq ⟨q, hq_eq⟩ (Quot.out e).1 (Quot.out e).2).mp hdvd
    rw [← hout, Sym2.mem_iff] at hxe
    simp only [S, cls, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hxe with rfl | rfl
    · rfl
    · exact hmod.symm
  have hfib_le : ∀ r : Fin d,
      (Finset.univ.filter fun e : {e // e ∈ E_d} ↦ cls e = r).card ≤ (q - 1) / 2 := fun r ↦ by
    let E_r := E.filter fun e ↦ ∀ x ∈ e, x ∈ S r
    have hinj : (Finset.univ.filter fun e : {e // e ∈ E_d} ↦ cls e = r).card ≤ E_r.card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun e he ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp e.2).1,
          fun x hx ↦ (Finset.mem_filter.mp he).2 ▸ hcls_mem e x hx⟩)
        (fun _ _ _ _ h12 ↦ Subtype.ext h12)
    have h2 : 2 * E_r.card ≤ (S r).card := two_mul_card_edges_in_set_le hF.1 (S r)
    rw [card_congrClass_of_mul_eq hq_eq r] at h2
    rcases hq_odd with ⟨m, rfl⟩; omega
  have htotal : E_d.card ≤ d * ((q - 1) / 2) := by
    calc
      E_d.card = Fintype.card {e // e ∈ E_d} := (Fintype.card_coe E_d).symm
      _ = ∑ r : Fin d, (Finset.univ.filter fun e : {e // e ∈ E_d} ↦ cls e = r).card := by
          rw [← Finset.card_univ (α := {e // e ∈ E_d}),
            Finset.card_eq_sum_card_fiberwise (f := cls) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)]
      _ ≤ ∑ _ : Fin d, (q - 1) / 2 := Finset.sum_le_sum fun r _ ↦ hfib_le r
      _ = d * ((q - 1) / 2) := by simp
  rcases hq_odd with ⟨m, rfl⟩
  have hcalc : d * ((2 * m + 1 - 1) / 2) = (2 * n - d) / 2 := by
    have h1 : (2 * m + 1 - 1) / 2 = m := by omega
    have hmul : d * (2 * m + 1) = 2 * (d * m) + d := by ring
    rw [h1, hq_eq, hmul]; omega
  exact htotal.trans_eq hcalc

/-- Existential form of the divisor multiplicity bound: if $K_{2n}$ admits a perfect matching
whose circular edge-length multiset is $L$, then for every divisor $d \mid 2n$ with $d \nmid n$,
at most $(2n - d) / 2$ elements of $L$ are multiples of $d$. -/
theorem card_filter_dvd_le_of_exists_isPerfectMatching {n : ℕ} {L : Multiset ℕ}
    (hF : ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F = L)
    {d : ℕ} (hd : d ∣ 2 * n) (hdn : ¬ d ∣ n) :
    (L.filter (d ∣ ·)).card ≤ (2 * n - d) / 2 := by
  rcases hF with ⟨F, hpm, hL⟩
  exact card_filter_dvd_le_of_isPerfectMatching hpm hL hd hdn

/-! ### 2. Parity Condition on Even Edge Lengths -/

private theorem card_filter_pair {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    {u w : α} (hne : u ≠ w) :
    (({u, w} : Finset α).filter p).card = (if p u then 1 else 0) + (if p w then 1 else 0) := by
  by_cases hu : p u <;> by_cases hw : p w <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hu, hw, Finset.card_pair hne]

private theorem parity_fiber_equation {n r : ℕ} (hr : r < 2)
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph} (hF : F.IsPerfectMatching) :
    n = 2 * ((Set.toFinite F.edgeSet).toFinset.filter fun e ↦ ∀ x ∈ e, x.val % 2 = r).card +
      ((Set.toFinite F.edgeSet).toFinset.filter fun e ↦ ¬ Even (edgeLength e)).card := by
  classical
  let E := (Set.toFinite F.edgeSet).toFinset
  let E_r := E.filter fun e ↦ ∀ x ∈ e, x.val % 2 = r
  let E_odd := E.filter fun e ↦ ¬ Even (edgeLength e)
  let V_r : Finset (Fin (2 * n)) := Finset.univ.filter fun u ↦ u.val % 2 = r
  have hev_v : Even (2 * n) := ⟨n, by ring⟩
  let toE : Fin (2 * n) → {e // e ∈ E} := fun x ↦
    ⟨(hF.1.toEdge ⟨x, hF.2 x⟩).1,
      (Set.Finite.mem_toFinset _).mpr (hF.1.toEdge ⟨x, hF.2 x⟩).2⟩
  have hpre_r : ∀ e : {e // e ∈ E},
      (V_r.filter fun x ↦ toE x = e).card =
        (if e.1 ∈ E_r then 2 else 0) + (if e.1 ∈ E_odd then 1 else 0) := by
    rintro ⟨e, he⟩
    have heF : e ∈ F.edgeSet := (Set.Finite.mem_toFinset _).mp he
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : F.Adj u w := heF
      have hset_mem : ∀ x : Fin (2 * n), toE x = ⟨s(u, w), he⟩ ↔ x ∈ ({u, w} : Finset _) := by
        intro x
        simp only [Finset.mem_insert, Finset.mem_singleton, toE, Subtype.mk.injEq]
        have hpre := Set.ext_iff.mp (hF.1.toEdge_preimage_singleton hadj) ⟨x, hF.2 x⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
          Subtype.mk.injEq] at hpre
        exact ⟨fun hx ↦ hpre.mp (Subtype.ext hx), fun hx ↦ congrArg Subtype.val (hpre.mpr hx)⟩
      have hfilt : (V_r.filter fun x ↦ toE x = ⟨s(u, w), he⟩) =
          ({u, w} : Finset (Fin (2 * n))).filter (fun x ↦ x.val % 2 = r) := by
        ext x; simp only [V_r, Finset.mem_filter, Finset.mem_univ, true_and, hset_mem x, and_comm]
      have hmem_Er : s(u, w) ∈ E_r ↔ u.val % 2 = r ∧ w.val % 2 = r := by
        simp only [E_r, Finset.mem_filter, he, true_and]
        exact ⟨fun h ↦ ⟨h u (Sym2.mem_mk_left u w), h w (Sym2.mem_mk_right u w)⟩,
          fun ⟨hu, hw⟩ x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
      have hmem_Eo : s(u, w) ∈ E_odd ↔ u.val % 2 ≠ w.val % 2 := by
        simp only [E_odd, Finset.mem_filter, he, true_and, edgeLength_mk]
        rw [even_circDist_iff hev_v u w, Nat.even_iff, Nat.even_iff]; omega
      rw [hfilt, card_filter_pair _ hadj.ne]
      by_cases hu : u.val % 2 = r <;> by_cases hw : w.val % 2 = r
      · have hEr := hmem_Er.mpr ⟨hu, hw⟩; have hEo : s(u, w) ∉ E_odd := by rw [hmem_Eo]; omega
        simp [hu, hw, hEr, hEo]
      · have hEr : s(u, w) ∉ E_r := by rw [hmem_Er]; omega
        have hEo : s(u, w) ∈ E_odd := by rw [hmem_Eo]; omega
        simp [hu, hw, hEr, hEo]
      · have hEr : s(u, w) ∉ E_r := by rw [hmem_Er]; omega
        have hEo : s(u, w) ∈ E_odd := by rw [hmem_Eo]; omega
        simp [hu, hw, hEr, hEo]
      · have hEr : s(u, w) ∉ E_r := by rw [hmem_Er]; omega
        have hEo : s(u, w) ∉ E_odd := by rw [hmem_Eo]; omega
        simp [hu, hw, hEr, hEo]
  have hsum : V_r.card = ∑ e : {e // e ∈ E}, (V_r.filter fun x ↦ toE x = e).card :=
    Finset.card_eq_sum_card_fiberwise (f := toE) (s := V_r) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  rw [card_congrClass_of_mul_eq (q := n) rfl (⟨r, hr⟩ : Fin 2)] at hsum
  have hsum2 : ∑ e : {e // e ∈ E}, (V_r.filter fun x ↦ toE x = e).card =
      ∑ e ∈ E, ((if e ∈ E_r then 2 else 0) + (if e ∈ E_odd then 1 else 0)) := by
    rw [← Finset.sum_attach E]; exact Finset.sum_congr rfl fun e _ ↦ hpre_r e
  rw [hsum2, Finset.sum_add_distrib] at hsum
  have hs1 : ∑ e ∈ E, (if e ∈ E_r then 2 else 0) = 2 * E_r.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ E), Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  have hs2 : ∑ e ∈ E, (if e ∈ E_odd then 1 else 0) = E_odd.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ E), Finset.sum_const, smul_eq_mul,
      Nat.mul_one]
  change n = 2 * E_r.card + E_odd.card; omega

/-- If $F$ is a perfect matching of $K_{2n}$ with circular edge-length multiset $L$, then the
number of even integers in $L$ is even. -/
theorem even_card_filter_even_of_isPerfectMatching {n : ℕ} {L : Multiset ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph}
    (hF : F.IsPerfectMatching) (hL : edgeLengths F = L) :
    Even (L.filter Even).card := by
  classical
  subst hL
  rw [edgeLengths_def, Multiset.filter_map, Multiset.card_map]
  let E := (Set.toFinite F.edgeSet).toFinset
  let E_ev := E.filter fun e ↦ Even (edgeLength e)
  let E_0 := E.filter fun e ↦ ∀ x ∈ e, x.val % 2 = 0
  let E_1 := E.filter fun e ↦ ∀ x ∈ e, x.val % 2 = 1
  let E_odd := E.filter fun e ↦ ¬ Even (edgeLength e)
  have hev_v : Even (2 * n) := ⟨n, by ring⟩
  have hdisj : Disjoint E_0 E_1 := by
    rw [Finset.disjoint_left]
    intro e he0 he1
    induction e using Sym2.ind with
    | _ u _ =>
      have h0 := (Finset.mem_filter.mp he0).2 u (Sym2.mem_mk_left _ _)
      have h1 := (Finset.mem_filter.mp he1).2 u (Sym2.mem_mk_left _ _)
      omega
  have hunion : E_ev = E_0 ∪ E_1 := by
    ext e
    simp only [E_ev, E_0, E_1, Finset.mem_filter, Finset.mem_union]
    induction e using Sym2.ind with
    | _ u w =>
      rw [edgeLength_mk, even_circDist_iff hev_v u w, Nat.even_iff, Nat.even_iff]
      refine ⟨fun ⟨he, hiff⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hu : u.val % 2 = 0
        · exact Or.inl ⟨he, fun x hx ↦ by
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact hu
            · exact hiff.mp hu⟩
        · have hw : ¬ w.val % 2 = 0 := fun hw0 ↦ hu (hiff.mpr hw0)
          exact Or.inr ⟨he, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega⟩
      · rcases h with ⟨he, h0⟩ | ⟨he, h1⟩
        · have hu := h0 u (Sym2.mem_mk_left u w); have hw := h0 w (Sym2.mem_mk_right u w)
          exact ⟨he, by omega⟩
        · have hu := h1 u (Sym2.mem_mk_left u w); have hw := h1 w (Sym2.mem_mk_right u w)
          exact ⟨he, by omega⟩
  have h0 : n = 2 * E_0.card + E_odd.card := parity_fiber_equation (r := 0) (by omega) hF
  have h1 : n = 2 * E_1.card + E_odd.card := parity_fiber_equation (r := 1) (by omega) hF
  have hcard : E_ev.card = E_0.card + E_1.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  change Even E_ev.card
  exact ⟨E_0.card, by omega⟩

private theorem card_filter_replicate {α : Type*} (p : α → Prop) [DecidablePred p]
    (m : ℕ) (x : α) :
    ((Multiset.replicate m x).filter p).card = if p x then m else 0 := by
  induction m with
  | zero => simp
  | succ m ih => by_cases hp : p x <;> simp [Multiset.replicate_succ, hp, ih]

private theorem card_filter_even_multiplicityList (n : ℕ) (a : ℕ → ℕ) :
    ((multiplicityList n a).filter Even).card = ∑ i ∈ Finset.Icc 1 (n / 2), a (2 * i) := by
  rw [multiplicityList_def, Multiset.filter_bind, Multiset.card_bind]
  change (∑ x ∈ Finset.Icc 1 n, ((Multiset.replicate (a x) x).filter Even).card) = _
  simp_rw [card_filter_replicate]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x / 2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    rcases hx.2 with ⟨k, rfl⟩
    omega
  · intro x₁ hx₁ x₂ hx₂ h12
    simp only [Finset.mem_filter] at hx₁ hx₂
    rcases hx₁.2 with ⟨k₁, rfl⟩
    rcases hx₂.2 with ⟨k₂, rfl⟩
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    refine ⟨2 * i, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨i, by ring⟩⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx
    rcases hx.2 with ⟨k, rfl⟩
    congr 1
    omega

/-- If $F$ is a perfect matching of $K_{2n}$ with circular edge-length multiset
$L = \{1^{a_1}, 2^{a_2}, \dots, n^{a_n}\}$, then $\sum_{i=1}^{\lfloor n / 2 \rfloor} a_{2i}$ is
even. -/
theorem even_sum_even_multiplicity_of_isPerfectMatching {n : ℕ} {a : ℕ → ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph}
    (hF : F.IsPerfectMatching) (hL : edgeLengths F = multiplicityList n a) :
    Even (∑ i ∈ Finset.Icc 1 (n / 2), a (2 * i)) := by
  rw [← card_filter_even_multiplicityList n a]
  exact even_card_filter_even_of_isPerfectMatching hF hL

/-! ### 3. Congruence-Class Blowup and Decomposition -/

private theorem mul_add_lt_two_mul_mul {n c : ℕ} (u : Fin (2 * n)) (i : Fin c) :
    c * u.val + i.val < 2 * (n * c) := by
  have hu := u.isLt
  have hi := i.isLt
  nlinarith

/-- Embedding $u \mapsto cu + i$ into a fixed residue class modulo $c$ scales circular distance on
$K_{2n}$ by $c$ inside $K_{2nc}$. -/
theorem circDist_mul_add {n c : ℕ} (u w : Fin (2 * n)) (i : Fin c)
    {h₁ : c * u.val + i.val < 2 * (n * c)} {h₂ : c * w.val + i.val < 2 * (n * c)} :
    circDist ⟨c * u.val + i.val, h₁⟩ ⟨c * w.val + i.val, h₂⟩ = c * circDist u w := by
  have hlin : linearDist (⟨c * u.val + i.val, h₁⟩ : Fin (2 * (n * c))) ⟨c * w.val + i.val, h₂⟩ =
      c * linearDist u w := by
    by_cases hle : u.val ≤ w.val
    · have hle' : c * u.val + i.val ≤ c * w.val + i.val := by nlinarith
      rw [linearDist_eq_sub_of_le hle', linearDist_eq_sub_of_le hle]
      have hsub : c * w.val + i.val - (c * u.val + i.val) = c * w.val - c * u.val := by omega
      rw [hsub, ← Nat.mul_sub_left_distrib]
    · push Not at hle
      have hle' : c * w.val + i.val ≤ c * u.val + i.val := by nlinarith
      rw [linearDist_comm, linearDist_eq_sub_of_le hle',
        linearDist_comm u w, linearDist_eq_sub_of_le hle.le]
      have hsub : c * u.val + i.val - (c * w.val + i.val) = c * u.val - c * w.val := by omega
      rw [hsub, ← Nat.mul_sub_left_distrib]
  rw [circDist_def, circDist_def, hlin]
  have hsub2 : 2 * (n * c) - c * linearDist u w = c * (2 * n - linearDist u w) := by
    have hmul : 2 * (n * c) = c * (2 * n) := by ring
    rw [hmul, ← Nat.mul_sub_left_distrib]
  rw [hsub2, Nat.mul_min_mul_left]

private theorem val_sigma_univ {α : Type*} [Fintype α] (β : α → Type*) [∀ a, Fintype (β a)] :
    (Finset.univ : Finset ((a : α) × β a)).val =
      (Finset.univ : Finset α).val.bind fun a ↦
        (Finset.univ : Finset (β a)).val.map (Sigma.mk a) := by
  classical
  ext p
  have hlhs : (Finset.univ : Finset ((a : α) × β a)).val.count p = 1 :=
    Multiset.count_eq_one_of_mem (Finset.univ.nodup) (Finset.mem_univ p)
  rw [hlhs, Multiset.count_bind]
  change 1 = ∑ a : α, ((Finset.univ : Finset (β a)).val.map (Sigma.mk a)).count p
  have hterm : ∀ a : α, ((Finset.univ : Finset (β a)).val.map (Sigma.mk a)).count p =
      if a = p.1 then 1 else 0 := by
    intro a
    by_cases ha : a = p.1
    · subst ha
      simp only [↓reduceIte]
      refine Multiset.count_eq_one_of_mem
        (Multiset.Nodup.map sigma_mk_injective Finset.univ.nodup) ?_
      exact Multiset.mem_map.mpr ⟨p.2, Finset.mem_univ p.2, Sigma.eta p⟩
    · simp only [ha, ↓reduceIte]
      refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
      rcases Multiset.mem_map.mp hmem with ⟨b, _, hb⟩
      exact ha (congrArg Sigma.fst hb)
  simp_rw [hterm]
  simp

/-- Congruence-class blowup: given $c$ perfect matchings $F_0, \dots, F_{c-1}$ of $K_{2n}$,
embedding $F_i$ via $u \mapsto cu + i$ produces a perfect matching $G$ of $K_{2nc}$ whose circular
edge-length multiset is the union of $c \cdot \ell(F_i)$ over $i \in \mathrm{Fin}\,c$. -/
theorem exists_isPerfectMatching_map_mul {n c : ℕ} (hc : 0 < c)
    (F : Fin c → (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph)
    (hF : ∀ i, (F i).IsPerfectMatching) :
    ∃ G : (SimpleGraph.completeGraph (Fin (2 * (n * c)))).Subgraph,
      G.IsPerfectMatching ∧
        edgeLengths G = (Finset.univ : Finset (Fin c)).val.bind fun i ↦
          (edgeLengths (F i)).map (c * ·) := by
  classical
  let E : Fin c → Finset (Sym2 (Fin (2 * n))) := fun i ↦ (Set.toFinite (F i).edgeSet).toFinset
  let ι := (i : Fin c) × {e // e ∈ E i}
  have hcard_E : ∀ i, (E i).card = n := fun i ↦
    (Set.ncard_eq_toFinset_card (F i).edgeSet (Set.toFinite _)).symm.trans
      (ncard_edgeSet_of_isPerfectMatching (hF i))
  have hcard_ι : Fintype.card ι = n * c := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_coe, hcard_E]
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_comm]
  let u : ι → Fin (2 * (n * c)) := fun p ↦
    ⟨c * (Quot.out p.2.1).1.val + p.1.val, mul_add_lt_two_mul_mul _ _⟩
  let w : ι → Fin (2 * (n * c)) := fun p ↦
    ⟨c * (Quot.out p.2.1).2.val + p.1.val, mul_add_lt_two_mul_mul _ _⟩
  have hsurj : Function.Surjective (Sum.elim u w) := by
    intro x
    let i : Fin c := ⟨x.val % c, Nat.mod_lt _ hc⟩
    have hq_lt : x.val / c < 2 * n := by
      have hx := x.isLt
      have h1 : x.val < (2 * n) * c := by nlinarith
      exact (Nat.div_lt_iff_lt_mul hc).mpr h1
    let q : Fin (2 * n) := ⟨x.val / c, hq_lt⟩
    rcases (hF i).1 ((hF i).2 q) with ⟨q', hadj, _⟩
    have he_mem : s(q, q') ∈ E i := (Set.Finite.mem_toFinset _).mpr hadj
    let p : ι := ⟨i, ⟨s(q, q'), he_mem⟩⟩
    have hout : s((Quot.out p.2.1).1, (Quot.out p.2.1).2) = s(q, q') := Quot.out_eq s(q, q')
    have hx_eq : c * q.val + i.val = x.val := Nat.div_add_mod x.val c
    rcases Sym2.eq_iff.mp hout with ⟨h1, _⟩ | ⟨_, h2⟩
    · refine ⟨.inl p, Fin.ext ?_⟩
      change c * (Quot.out p.2.1).1.val + i.val = x.val
      rw [h1]
      exact hx_eq
    · refine ⟨.inr p, Fin.ext ?_⟩
      change c * (Quot.out p.2.1).2.val + i.val = x.val
      rw [h2]
      exact hx_eq
  have hinj : Function.Injective (Sum.elim u w) :=
    injective_sumElim_of_surjective hcard_ι hsurj
  refine ⟨subgraphOfDisjointPairs u w hinj,
    isPerfectMatching_subgraphOfDisjointPairs u w hinj hcard_ι, ?_⟩
  rw [edgeLengths_subgraphOfDisjointPairs, val_sigma_univ, Multiset.map_bind]
  refine Multiset.bind_congr fun i _ ↦ ?_
  rw [Multiset.map_map, edgeLengths_def, Multiset.map_map]
  have hattach_val : ((Finset.univ : Finset {e // e ∈ E i}).val.map Subtype.val) = (E i).val := by
    ext e
    by_cases he : e ∈ E i
    · have hr : (E i).val.count e = 1 := Multiset.count_eq_one_of_mem (E i).nodup he
      have hl : ((Finset.univ : Finset {e // e ∈ E i}).val.map Subtype.val).count e = 1 :=
        Multiset.count_eq_one_of_mem
          (Multiset.Nodup.map Subtype.val_injective Finset.univ.nodup)
          (Multiset.mem_map.mpr ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩)
      rw [hl, hr]
    · have hr : (E i).val.count e = 0 := Multiset.count_eq_zero.mpr he
      have hl : ((Finset.univ : Finset {e // e ∈ E i}).val.map Subtype.val).count e = 0 := by
        refine Multiset.count_eq_zero.mpr fun hm ↦ ?_
        rcases Multiset.mem_map.mp hm with ⟨⟨e', he'⟩, _, rfl⟩
        exact he he'
      rw [hl, hr]
  change ((Finset.univ : Finset {e // e ∈ E i}).val.map
    fun e ↦ circDist (u ⟨i, e⟩) (w ⟨i, e⟩)) = (E i).val.map (fun e ↦ c * edgeLength e)
  rw [← hattach_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  simp only [Function.comp_apply, u, w]
  rw [circDist_mul_add]
  have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
  rw [← edgeLength_mk, hout]

/-- Multiplicity-list form of congruence-class blowup: if $F_0, \dots, F_{c-1}$ are perfect
matchings of $K_{2n}$ with $\ell(F_i) = \{1^{a_{i,1}}, \dots, n^{a_{i,n}}\}$, then $K_{2nc}$
admits a perfect matching $G$ with $\ell(G) = \{c^{b_1}, (2c)^{b_2}, \dots, (nc)^{b_n}\}$ where
$b_j = \sum_{i=0}^{c-1} a_{i,j}$. -/
theorem exists_isPerfectMatching_multiplicity_mul {n c : ℕ} (hc : 0 < c)
    (a : Fin c → ℕ → ℕ)
    (F : Fin c → (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph)
    (hF : ∀ i, (F i).IsPerfectMatching)
    (hL : ∀ i, edgeLengths (F i) = multiplicityList n (a i)) :
    ∃ G : (SimpleGraph.completeGraph (Fin (2 * (n * c)))).Subgraph,
      G.IsPerfectMatching ∧
        edgeLengths G = (Finset.Icc 1 n).val.bind fun j ↦
          Multiset.replicate (∑ i : Fin c, a i j) (j * c) := by
  rcases exists_isPerfectMatching_map_mul hc F hF with ⟨G, hG, hGL⟩
  refine ⟨G, hG, hGL.trans ?_⟩
  ext x
  rw [Multiset.count_bind, Multiset.count_bind]
  change (∑ i : Fin c, ((edgeLengths (F i)).map (c * ·)).count x) =
    ∑ j ∈ Finset.Icc 1 n, (Multiset.replicate (∑ i : Fin c, a i j) (j * c)).count x
  by_cases hcx : c ∣ x
  · rcases hcx with ⟨k, rfl⟩
    have hcount_scale : ∀ L : Multiset ℕ, (L.map (c * ·)).count (c * k) = L.count k := by
      intro L
      exact Multiset.count_map_eq_count' (c * ·) L (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hc h) k
    simp_rw [hcount_scale, hL, count_multiplicityList, Multiset.count_replicate]
    have hmul_eq : ∀ j, j * c = c * k ↔ j = k := fun j ↦ by
      rw [Nat.mul_comm j c]
      exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hc h, fun h ↦ h ▸ rfl⟩
    simp_rw [hmul_eq]
    rw [Finset.sum_ite_eq' (Finset.Icc 1 n) k (fun j ↦ ∑ i : Fin c, a i j)]
    by_cases hk : 1 ≤ k ∧ k ≤ n
    · have hk_mem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr hk
      simp [hk, hk_mem]
    · have hk_not_mem : k ∉ Finset.Icc 1 n := fun hm ↦ hk (Finset.mem_Icc.mp hm)
      simp [hk, hk_not_mem]
  · have hzero_lhs : ∀ i : Fin c, ((edgeLengths (F i)).map (c * ·)).count x = 0 := by
      intro i
      refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
      rcases Multiset.mem_map.mp hmem with ⟨d, _, rfl⟩
      exact hcx ⟨d, rfl⟩
    have hzero_rhs : ∀ j ∈ Finset.Icc 1 n,
        (Multiset.replicate (∑ i : Fin c, a i j) (j * c)).count x = 0 := by
      intro j _
      rw [Multiset.count_replicate]
      split_ifs with hjx
      · exact False.elim (hcx ⟨j, by rw [← hjx, Nat.mul_comm]⟩)
      · rfl
    rw [Finset.sum_eq_zero fun i _ ↦ hzero_lhs i, Finset.sum_eq_zero hzero_rhs]

private def congrClassEmbed {n c : ℕ} (i : Fin c) : Fin (2 * n) ↪ Fin (2 * (n * c)) where
  toFun u := ⟨c * u.val + i.val, mul_add_lt_two_mul_mul u i⟩
  inj' u w h := by
    have hval : c * u.val + i.val = c * w.val + i.val := congrArg Fin.val h
    have hmul : c * u.val = c * w.val := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left i.pos hmul)

private def submatchingOfCongrClass {n c : ℕ}
    (F : (SimpleGraph.completeGraph (Fin (2 * (n * c)))).Subgraph) (i : Fin c) :
    (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph where
  verts := Set.univ
  Adj u w := F.Adj (congrClassEmbed i u) (congrClassEmbed i w)
  adj_sub h heq := h.ne (congrArg (congrClassEmbed i) heq)
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ h.symm⟩

private theorem mod_congrClassEmbed {n c : ℕ} (i : Fin c) (u : Fin (2 * n)) :
    (congrClassEmbed i u).val % c = i.val := by
  change (c * u.val + i.val) % c = i.val
  rw [Nat.mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- Congruence-class decomposition: if $F$ is a perfect matching of $K_{2nc}$ whose circular edge
lengths are all multiples of $c > 0$, then restricting $F$ to the $c$ residue classes modulo $c$
and relabeling via $u \mapsto (u - i) / c$ yields $c$ perfect matchings $F_0, \dots, F_{c-1}$ of
$K_{2n}$ such that $\ell(F) = \bigsqcup_{i=0}^{c-1} c \cdot \ell(F_i)$. -/
theorem exists_isPerfectMatching_of_forall_dvd {n c : ℕ} (hc : 0 < c)
    {F : (SimpleGraph.completeGraph (Fin (2 * (n * c)))).Subgraph}
    (hF : F.IsPerfectMatching) (hdvd : ∀ d ∈ edgeLengths F, c ∣ d) :
    ∃ F_sub : Fin c → (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      (∀ i, (F_sub i).IsPerfectMatching) ∧
        edgeLengths F = (Finset.univ : Finset (Fin c)).val.bind fun i ↦
          (edgeLengths (F_sub i)).map (c * ·) := by
  classical
  have hc_dvd_v : c ∣ 2 * (n * c) := ⟨2 * n, by ring⟩
  have hadj_mod : ∀ {x y : Fin (2 * (n * c))}, F.Adj x y → x.val % c = y.val % c := fun hadj ↦
    (dvd_circDist_iff_mod_eq hc_dvd_v _ _).mp <| hdvd _ <| by
      rw [edgeLengths_def, Multiset.mem_map]
      exact ⟨_, (Set.Finite.mem_toFinset _).mpr hadj, edgeLength_mk _ _⟩
  let F_sub : Fin c → (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph :=
    submatchingOfCongrClass F
  have hdiv_lt : ∀ x : Fin (2 * (n * c)), x.val / c < 2 * n := fun x ↦
    (Nat.div_lt_iff_lt_mul hc).mpr (by have := x.isLt; nlinarith)
  have hemb_div : ∀ (x : Fin (2 * (n * c))) (i : Fin c), x.val % c = i.val →
      congrClassEmbed i ⟨x.val / c, hdiv_lt x⟩ = x := fun x i hmod ↦ by
    apply Fin.ext; change c * (x.val / c) + i.val = x.val
    rw [← hmod]; exact Nat.div_add_mod x.val c
  have hpm : ∀ i, (F_sub i).IsPerfectMatching := fun i ↦
    ⟨fun u _ ↦ by
      rcases hF.1 (hF.2 (congrClassEmbed i u)) with ⟨y, hadj, hy_uniq⟩
      have hy_mod : y.val % c = i.val := (hadj_mod hadj).symm.trans (mod_congrClassEmbed i u)
      have hemb_w := hemb_div y i hy_mod
      exact ⟨⟨y.val / c, hdiv_lt y⟩, by change F.Adj _ _; rwa [hemb_w], fun w' hw' ↦
        (congrClassEmbed i).injective ((hy_uniq _ hw').trans hemb_w.symm)⟩,
     fun _ ↦ Set.mem_univ _⟩
  refine ⟨F_sub, hpm, ?_⟩
  let E := (Set.toFinite F.edgeSet).toFinset
  let E_sub : Fin c → Finset (Sym2 (Fin (2 * n))) := fun i ↦
    (Set.toFinite (F_sub i).edgeSet).toFinset
  have hE_eq : E.val = (Finset.univ : Finset (Fin c)).val.bind fun i ↦
      (E_sub i).val.map (Sym2.map (congrClassEmbed i)) := by
    ext e; rw [Multiset.count_bind]
    change E.val.count e = ∑ i : Fin c, ((E_sub i).val.map (Sym2.map (congrClassEmbed i))).count e
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hadj : F.Adj x y
      · rw [Multiset.count_eq_one_of_mem E.nodup ((Set.Finite.mem_toFinset _).mpr hadj)]
        let i₀ : Fin c := ⟨x.val % c, Nat.mod_lt _ hc⟩
        have hterm : ∀ i : Fin c,
            ((E_sub i).val.map (Sym2.map (congrClassEmbed i))).count s(x, y) =
              if i = i₀ then 1 else 0 := fun i ↦ by
          by_cases hi : i = i₀
          · rw [hi]; simp only [↓reduceIte]
            have hx_eq := hemb_div x i₀ rfl
            have hy_eq := hemb_div y i₀ (hadj_mod hadj).symm
            have hmem_sub : s(⟨x.val / c, hdiv_lt x⟩, ⟨y.val / c, hdiv_lt y⟩) ∈ E_sub i₀ := by
              rw [Set.Finite.mem_toFinset]
              change F.Adj (congrClassEmbed i₀ _) (congrClassEmbed i₀ _)
              rwa [hx_eq, hy_eq]
            refine Multiset.count_eq_one_of_mem
              (Multiset.Nodup.map (Sym2.map.injective (congrClassEmbed i₀).injective)
                (E_sub i₀).nodup)
              (Multiset.mem_map.mpr ⟨_, hmem_sub, by simp [hx_eq, hy_eq]⟩)
          · simp only [hi, ↓reduceIte]
            refine Multiset.count_eq_zero.mpr fun hm ↦ ?_
            rcases Multiset.mem_map.mp hm with ⟨e', _, heq⟩
            induction e' using Sym2.ind with
            | _ u' w' =>
              have hmem : congrClassEmbed i u' ∈ s(x, y) := heq ▸ Sym2.mem_mk_left _ _
              have hu'_mod := mod_congrClassEmbed i u'
              rcases Sym2.mem_iff.mp hmem with h1 | h2
              · exact hi (Fin.ext (by rw [← hu'_mod, h1]))
              · exact hi (Fin.ext (by rw [← hu'_mod, h2, ← hadj_mod hadj]))
        simp_rw [hterm]; simp
      · rw [Multiset.count_eq_zero.mpr fun hm ↦ hadj ((Set.Finite.mem_toFinset _).mp hm)]
        symm; refine Finset.sum_eq_zero fun i _ ↦ Multiset.count_eq_zero.mpr fun hm ↦ ?_
        rcases Multiset.mem_map.mp hm with ⟨e', he', heq⟩
        have he'_adj : e' ∈ (F_sub i).edgeSet := (Set.Finite.mem_toFinset _).mp he'
        induction e' using Sym2.ind with
        | _ u' w' =>
          have hxy_edge : s(x, y) ∈ F.edgeSet := by
            rw [← heq]; exact (he'_adj : F.Adj _ _)
          exact hadj hxy_edge
  rw [edgeLengths_def]; change E.val.map edgeLength = _
  rw [hE_eq, Multiset.map_bind]
  refine Multiset.bind_congr fun i _ ↦ ?_
  rw [Multiset.map_map, edgeLengths_def, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u w =>
    simp only [Function.comp_apply, Sym2.map_mk, edgeLength_mk, congrClassEmbed]
    exact circDist_mul_add u w i

/-- Multiplicity-list form of congruence-class decomposition: if $F$ is a perfect matching of
$K_{2nc}$ with $\ell(F) = \{c^{b_1}, (2c)^{b_2}, \dots, (nc)^{b_n}\}$, then there exist $c$
perfect matchings $F_0, \dots, F_{c-1}$ of $K_{2n}$ and multiplicities $a_{i,j}$ such that
$\ell(F_i) = \{1^{a_{i,1}}, \dots, n^{a_{i,n}}\}$ and $b_j = \sum_{i=0}^{c-1} a_{i,j}$ for every
$j \in [1, n]$. -/
theorem exists_isPerfectMatching_of_multiplicity_mul {n c : ℕ} (hc : 0 < c) {b : ℕ → ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * (n * c)))).Subgraph}
    (hF : F.IsPerfectMatching)
    (hL : edgeLengths F = (Finset.Icc 1 n).val.bind fun j ↦ Multiset.replicate (b j) (j * c)) :
    ∃ (F_sub : Fin c → (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph)
      (a : Fin c → ℕ → ℕ),
      (∀ i, (F_sub i).IsPerfectMatching) ∧
      (∀ i, edgeLengths (F_sub i) = multiplicityList n (a i)) ∧
      (∀ j ∈ Finset.Icc 1 n, b j = ∑ i : Fin c, a i j) := by
  have hdvd : ∀ d ∈ edgeLengths F, c ∣ d := fun d hd ↦ by
    rw [hL, Multiset.mem_bind] at hd
    rcases hd with ⟨j, _, hmem⟩
    exact ⟨j, by rw [Multiset.eq_of_mem_replicate hmem, Nat.mul_comm]⟩
  rcases exists_isPerfectMatching_of_forall_dvd hc hF hdvd with ⟨F_sub, hpm, hbind⟩
  let a : Fin c → ℕ → ℕ := fun i j ↦ (edgeLengths (F_sub i)).count j
  have ha_list : ∀ i, edgeLengths (F_sub i) = multiplicityList n (a i) := fun i ↦
    eq_multiplicityList_count fun d hd ↦
      ⟨(mem_edgeLengths_bounds hd).1, by have := (mem_edgeLengths_bounds hd).2; omega⟩
  refine ⟨F_sub, a, hpm, ha_list, fun j hj ↦ ?_⟩
  have hcount := congrArg (fun M : Multiset ℕ ↦ M.count (j * c)) (hL.symm.trans hbind)
  rw [Multiset.count_bind, Multiset.count_bind] at hcount
  change (∑ k ∈ Finset.Icc 1 n, (Multiset.replicate (b k) (k * c)).count (j * c)) =
    ∑ i : Fin c, ((edgeLengths (F_sub i)).map (c * ·)).count (j * c) at hcount
  have hlhs : (∑ k ∈ Finset.Icc 1 n, (Multiset.replicate (b k) (k * c)).count (j * c)) = b j := by
    simp_rw [Multiset.count_replicate]
    have hmul_eq : ∀ k, k * c = j * c ↔ k = j := fun k ↦
      ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hc h, fun h ↦ h ▸ rfl⟩
    simp_rw [hmul_eq]; rw [Finset.sum_ite_eq' (Finset.Icc 1 n) j b]; simp [hj]
  have hrhs : ∀ i : Fin c, ((edgeLengths (F_sub i)).map (c * ·)).count (j * c) = a i j := fun i ↦ by
    rw [Nat.mul_comm j c]
    exact Multiset.count_map_eq_count' (c * ·) (edgeLengths (F_sub i))
      (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hc h) j
  rw [hlhs] at hcount
  exact hcount.trans (Finset.sum_congr rfl fun i _ ↦ hrhs i)

/-- On $K_{20}$, there is no perfect matching whose circular edge-length multiset is
$\{4^3, 6^7\}$. -/
theorem not_exists_isPerfectMatching_K20_four3_six7 :
    ¬ ∃ F : (SimpleGraph.completeGraph (Fin 20)).Subgraph,
        F.IsPerfectMatching ∧
          edgeLengths F = Multiset.replicate 3 4 + Multiset.replicate 7 6 := by
  rintro ⟨F, hF, hL⟩
  let F' : (SimpleGraph.completeGraph (Fin (2 * (5 * 2)))).Subgraph := castSubgraph rfl F
  have hF' : F'.IsPerfectMatching := (isPerfectMatching_castSubgraph rfl).mpr hF
  let b : ℕ → ℕ := fun j ↦ if j = 2 then 3 else if j = 3 then 7 else 0
  have hL' : edgeLengths F' =
      (Finset.Icc 1 5).val.bind fun j ↦ Multiset.replicate (b j) (j * 2) := by
    rw [edgeLengths_castSubgraph, hL]; decide
  rcases exists_isPerfectMatching_of_multiplicity_mul (n := 5) (c := 2) (by omega) hF' hL' with
    ⟨F_sub, a, hpm, ha_list, hb_sum⟩
  have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hb2 : 3 = a 0 2 + a 1 2 := by simpa [b, huniv2] using hb_sum 2 (by decide)
  have hb4 : 0 = a 0 4 + a 1 4 := by simpa [b, huniv2] using hb_sum 4 (by decide)
  have hev : ∀ (i : Fin 2), a i 4 = 0 → Even (a i 2) := fun i h4 ↦ by
    have hev_i := even_sum_even_multiplicity_of_isPerfectMatching (hpm i) (ha_list i)
    have hicc : Finset.Icc 1 (5 / 2) = {1, 2} := by decide
    rw [hicc] at hev_i; simpa [h4] using hev_i
  rcases hev 0 (by omega) with ⟨k₀, hk₀⟩
  rcases hev 1 (by omega) with ⟨k₁, hk₁⟩
  omega

/-! ### 4. Uniform Single-Length Lists $\{x^n\}$ -/

private theorem injective_linear_grid_mod {n x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hdn : Nat.gcd x (2 * n) ∣ n) :
    let d := Nat.gcd x (2 * n)
    Function.Injective (fun p : Fin (2 * (n / d)) × Fin d ↦
      (⟨(p.1.val * x + p.2.val) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n))) := by
  intro d p₁ p₂ hp
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (2 * n) (by omega)
  have hd_x : d ∣ x := Nat.gcd_dvd_left x (2 * n)
  have hd_2n : d ∣ 2 * n := Nat.gcd_dvd_right x (2 * n)
  have hmod_2n : (p₁.1.val * x + p₁.2.val) % (2 * n) = (p₂.1.val * x + p₂.2.val) % (2 * n) :=
    congrArg Fin.val hp
  have hj_eq : p₁.2 = p₂.2 := by
    have hmod_d := congrArg (· % d) hmod_2n
    rw [Nat.mod_mod_of_dvd _ hd_2n, Nat.mod_mod_of_dvd _ hd_2n] at hmod_d
    rcases hd_x with ⟨x', hx'⟩
    have hrem : ∀ (k : ℕ) (j : Fin d), (k * (d * x') + j.val) % d = j.val := fun k j ↦ by
      have hrw : k * (d * x') + j.val = j.val + (k * x') * d := by ring
      rw [hrw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    rw [hx', hrem, hrem] at hmod_d
    exact Fin.ext hmod_d
  have hk_eq : p₁.1 = p₂.1 := by
    have hmeq : p₁.1.val * x + p₁.2.val ≡ p₂.1.val * x + p₁.2.val [MOD 2 * n] := by
      rw [Nat.ModEq, hmod_2n, hj_eq]
    have hmeq_mul : p₁.1.val * x ≡ p₂.1.val * x [MOD 2 * n] :=
      Nat.ModEq.add_right_cancel' p₁.2.val hmeq
    have hx_eq : x = d * (x / d) := (Nat.mul_div_cancel' hd_x).symm
    have h2n_div : (2 * n) / d = 2 * (n / d) := by
      rcases hdn with ⟨m, hm⟩
      have h1 : 2 * n = d * (2 * m) := by nlinarith
      rw [h1, hm, Nat.mul_div_right _ hd_pos, Nat.mul_div_right _ hd_pos]
    have h2n_eq : 2 * n = d * (2 * (n / d)) := h2n_div ▸ (Nat.mul_div_cancel' hd_2n).symm
    have hcop : Nat.Coprime (x / d) (2 * (n / d)) := h2n_div ▸ Nat.coprime_div_gcd_div_gcd hd_pos
    have hmul_rw : ∀ k : ℕ, d * (k * (x / d)) = k * x := fun k ↦ by
      calc d * (k * (x / d)) = k * (d * (x / d)) := by ring
      _ = k * x := by rw [← hx_eq]
    have hmeq_scaled : d * (p₁.1.val * (x / d)) ≡ d * (p₂.1.val * (x / d))
        [MOD d * (2 * (n / d))] := by rwa [hmul_rw, hmul_rw, ← h2n_eq]
    have hmeq_k : p₁.1.val ≡ p₂.1.val [MOD 2 * (n / d)] :=
      (Nat.ModEq.mul_left_cancel' (by omega) hmeq_scaled).cancel_right_of_coprime hcop.symm
    exact Fin.ext (hmeq_k.eq_of_lt_of_lt p₁.1.isLt p₂.1.isLt)
  exact Prod.ext hk_eq hj_eq

/-- For $1 \le x \le n$, the complete graph $K_{2n}$ admits a perfect matching whose circular
edge-length multiset is $\{x^n\}$ if and only if $\gcd(x, 2n) \mid n$. -/
theorem exists_isPerfectMatching_replicate_iff {n x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F = Multiset.replicate n x) ↔
      Nat.gcd x (2 * n) ∣ n := by
  let d := Nat.gcd x (2 * n)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (2 * n) (by omega)
  refine ⟨fun ⟨F, hF, hL⟩ ↦ ?_, fun hdn ↦ ?_⟩
  · by_contra hdn
    have hle := card_filter_dvd_le_of_isPerfectMatching hF hL (Nat.gcd_dvd_right x (2 * n)) hdn
    rw [card_filter_replicate] at hle
    simp only [Nat.gcd_dvd_left x (2 * n), ↓reduceIte] at hle; omega
  · let ι := Fin (n / d) × Fin d
    have hcard_ι : Fintype.card ι = n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.div_mul_cancel hdn
    let grid : Fin (2 * (n / d)) × Fin d → Fin (2 * n) := fun p ↦
      ⟨(p.1.val * x + p.2.val) % (2 * n), Nat.mod_lt _ (by omega)⟩
    let step : ι ⊕ ι → Fin (2 * (n / d)) × Fin d
      | .inl p => (⟨2 * p.1.val, by omega⟩, p.2)
      | .inr p => (⟨2 * p.1.val + 1, by omega⟩, p.2)
    have hstep_inj : Function.Injective step := by
      rintro (p₁ | p₁) (p₂ | p₂) h <;> injection h with hk hj <;>
        have hk' := congrArg Fin.val hk
      · change 2 * p₁.1.val = 2 * p₂.1.val at hk'
        exact congrArg Sum.inl (Prod.ext (Fin.ext (by omega)) hj)
      · change 2 * p₁.1.val = 2 * p₂.1.val + 1 at hk'; omega
      · change 2 * p₁.1.val + 1 = 2 * p₂.1.val at hk'; omega
      · change 2 * p₁.1.val + 1 = 2 * p₂.1.val + 1 at hk'
        exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) hj)
    let u : ι → Fin (2 * n) := fun p ↦ grid (step (.inl p))
    let w : ι → Fin (2 * n) := fun p ↦ grid (step (.inr p))
    have hinj : Function.Injective (Sum.elim u w) := by
      have hsum_eq : Sum.elim u w = grid ∘ step := by ext (_ | _) <;> rfl
      rw [hsum_eq]; exact (injective_linear_grid_mod hx1 hxn hdn).comp hstep_inj
    refine ⟨subgraphOfDisjointPairs u w hinj,
      isPerfectMatching_subgraphOfDisjointPairs u w hinj hcard_ι, ?_⟩
    rw [edgeLengths_subgraphOfDisjointPairs]
    have hdist : ∀ p : ι, circDist (u p) (w p) = x := fun p ↦ by
      have hw_eq : w p = ⟨((2 * p.1.val * x + p.2.val) + x) % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (congrArg (· % (2 * n)) (by change (2 * p.1.val + 1) * x + p.2.val = _; ring))
      rw [hw_eq]; exact circDist_mod_add (2 * p.1.val * x + p.2.val) (by omega)
    rw [Multiset.map_congr rfl fun p _ ↦ hdist p, Multiset.map_const']
    change Multiset.replicate (Finset.univ : Finset ι).card x = Multiset.replicate n x
    rw [Finset.card_univ, hcard_ι]

/-- Explicit perfect matching of $K_{24}$ realizing $\{9^{12}\}$ via pairs
$\{18i + j, 18i + 9 + j\} \bmod 24$ for $(i, j) \in \mathrm{Fin}\,4 \times \mathrm{Fin}\,3$. -/
def uniformMatchingK24Nine : (SimpleGraph.completeGraph (Fin 24)).Subgraph :=
  subgraphOfDisjointPairs
    (fun p : Fin 4 × Fin 3 ↦ ⟨(18 * p.1.val + p.2.val) % 24, Nat.mod_lt _ (by omega)⟩)
    (fun p : Fin 4 × Fin 3 ↦ ⟨(18 * p.1.val + 9 + p.2.val) % 24, Nat.mod_lt _ (by omega)⟩)
    (by decide)

/-- `uniformMatchingK24Nine` is a perfect matching of $K_{24}$ with circular edge-length multiset
$\{9^{12}\}$, witnessing $\gcd(9, 24) = 3 \mid 12$. -/
theorem uniformMatchingK24Nine_spec :
    uniformMatchingK24Nine.IsPerfectMatching ∧
      edgeLengths uniformMatchingK24Nine = Multiset.replicate 12 9 ∧
      Nat.gcd 9 24 = 3 ∧ 3 ∣ 12 := by
  refine ⟨isPerfectMatching_subgraphOfDisjointPairs (n := 12) _ _ _ (by decide), ?_,
    by decide, by decide⟩
  rw [uniformMatchingK24Nine, edgeLengths_subgraphOfDisjointPairs]
  simp_rw [circDist_def, linearDist_def]; decide

/-! ### 5. Non-Existence for Almost-Antipodal Lists $\{x, y, n^{n-2}\}$ -/

private def antipodalVert {n : ℕ} (hn : 0 < n) (u : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(u.val + n) % (2 * n), Nat.mod_lt _ (by omega)⟩

private theorem val_antipodalVert {n : ℕ} (hn : 0 < n) (u : Fin (2 * n)) :
    (antipodalVert hn u).val = if u.val < n then u.val + n else u.val - n := by
  change (u.val + n) % (2 * n) = _; have hu := u.isLt
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt (by omega)
  · conv_lhs => rw [show u.val + n = (u.val - n) + 2 * n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem antipodalVert_involutive {n : ℕ} (hn : 0 < n) (u : Fin (2 * n)) :
    antipodalVert hn (antipodalVert hn u) = u := by
  apply Fin.ext; have hu := u.isLt; rw [val_antipodalVert, val_antipodalVert]; split_ifs <;> omega

private theorem circDist_eq_half_iff_eq_antipodalVert {n : ℕ} (hn : 0 < n) (u w : Fin (2 * n)) :
    circDist u w = n ↔ w = antipodalVert hn u := by
  have hu := u.isLt; have hw := w.isLt
  rw [circDist_def, Fin.ext_iff, val_antipodalVert, linearDist_def]; split_ifs <;> omega

private theorem circDist_antipodalVert {n : ℕ} (hn : 0 < n) (u w : Fin (2 * n)) :
    circDist (antipodalVert hn u) (antipodalVert hn w) = circDist u w := by
  have hu := u.isLt; have hw := w.isLt
  rw [circDist_def, circDist_def, linearDist_def, linearDist_def,
    val_antipodalVert, val_antipodalVert]; split_ifs <;> omega

/-- For integers $1 \le x < y < n$, there is no perfect matching of $K_{2n}$ whose circular
edge-length multiset is $\{x, y, n^{n-2}\}$. -/
theorem not_exists_isPerfectMatching_pair_add_antipodal {n x y : ℕ}
    (hx : 1 ≤ x) (hxy : x < y) (hyn : y < n) :
    ¬ ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
        F.IsPerfectMatching ∧
          edgeLengths F = ({x, y} : Multiset ℕ) + Multiset.replicate (n - 2) n := by
  classical
  rintro ⟨F, hF, hL⟩
  have hn : 0 < n := by omega
  let E := (Set.toFinite F.edgeSet).toFinset
  let E_short := E.filter fun e ↦ edgeLength e < n
  have hshort_lengths : E_short.val.map edgeLength = ({x, y} : Multiset ℕ) := by
    have hfilt := congrArg (Multiset.filter (· < n)) hL
    rw [edgeLengths_def, Multiset.filter_map] at hfilt
    change E_short.val.map edgeLength =
      Multiset.filter (· < n) (({x, y} : Multiset ℕ) + Multiset.replicate (n - 2) n) at hfilt
    have hpair : Multiset.filter (· < n) ({x, y} : Multiset ℕ) = {x, y} := by
      have hx_lt : x < n := by omega
      simp [hx_lt, hyn]
    have hrep : Multiset.filter (· < n) (Multiset.replicate (n - 2) n) = 0 := by
      rw [← Multiset.card_eq_zero, card_filter_replicate]; simp
    rwa [Multiset.filter_add, hpair, hrep, add_zero] at hfilt
  have hshort_card : E_short.card = 2 := by
    simpa [Multiset.card_map] using congrArg Multiset.card hshort_lengths
  rcases Finset.card_eq_two.mp hshort_card with ⟨e₁, e₂, _, hE_short_eq⟩
  have hlen_ne : edgeLength e₁ ≠ edgeLength e₂ := fun heq ↦ by
    have hall_eq : ∀ d ∈ ({x, y} : Multiset ℕ), d = edgeLength e₂ := fun d hd ↦ by
      rw [← hshort_lengths, Multiset.mem_map] at hd
      rcases hd with ⟨e, he, rfl⟩; change e ∈ E_short at he
      rw [hE_short_eq, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> [exact heq; rfl]
    have hx_eq := hall_eq x (by simp); have hy_eq := hall_eq y (by simp); omega
  have he₁_mem : e₁ ∈ E_short := hE_short_eq ▸ Finset.mem_insert_self _ _
  have he₁_adj : e₁ ∈ F.edgeSet := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he₁_mem).1
  have he₁_lt : edgeLength e₁ < n := (Finset.mem_filter.mp he₁_mem).2
  induction e₁ using Sym2.ind with
  | _ a b =>
    have hadj_ab : F.Adj a b := he₁_adj
    rw [edgeLength_mk] at he₁_lt hlen_ne
    have hant_in_e₂ : ∀ {u w : Fin (2 * n)}, F.Adj u w → circDist u w < n → s(u, w) = s(a, b) →
        antipodalVert hn u ∈ e₂ := fun {u w} hadj_uw hlt_uw heq_uw ↦ by
      rcases hF.1 (hF.2 (antipodalVert hn u)) with ⟨z, hadj_uz, _⟩
      have hz_short : s(antipodalVert hn u, z) ∈ E_short := by
        refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hadj_uz, ?_⟩
        rw [edgeLength_mk]; have hle := circDist_le_half (antipodalVert hn u) z
        by_contra hnot_lt
        have hz_eq : z = u :=
          ((circDist_eq_half_iff_eq_antipodalVert hn _ _).mp (by omega)).trans
            (antipodalVert_involutive hn u)
        rw [hz_eq] at hadj_uz
        rcases hF.1 (hF.2 u) with ⟨_, _, huniq⟩
        have hw_eq : w = antipodalVert hn u :=
          (huniq w hadj_uw).trans (huniq _ hadj_uz.symm).symm
        have hcd := (circDist_eq_half_iff_eq_antipodalVert hn u w).mpr hw_eq; omega
      rw [hE_short_eq, Finset.mem_insert, Finset.mem_singleton] at hz_short
      rcases hz_short with hz_e₁ | hz_e₂
      · exfalso
        rcases Sym2.mem_iff.mp (heq_uw ▸ hz_e₁ ▸ Sym2.mem_mk_left _ _ :
            antipodalVert hn u ∈ s(u, w)) with h1 | h2
        · have hcd := (circDist_eq_half_iff_eq_antipodalVert hn u u).mpr h1.symm
          rw [circDist_self] at hcd; omega
        · have hcd := (circDist_eq_half_iff_eq_antipodalVert hn u w).mpr h2.symm; omega
      · exact hz_e₂ ▸ Sym2.mem_mk_left _ _
    have ha_in : antipodalVert hn a ∈ e₂ := hant_in_e₂ hadj_ab he₁_lt rfl
    have hb_in : antipodalVert hn b ∈ e₂ :=
      hant_in_e₂ hadj_ab.symm (circDist_comm a b ▸ he₁_lt) Sym2.eq_swap
    have hant_ne : antipodalVert hn a ≠ antipodalVert hn b := fun h ↦
      hadj_ab.ne <| (antipodalVert_involutive hn a).symm.trans <|
        (congrArg (antipodalVert hn) h).trans (antipodalVert_involutive hn b)
    have he₂_eq : e₂ = s(antipodalVert hn a, antipodalVert hn b) := by
      induction e₂ using Sym2.ind with
      | _ c d =>
        rcases Sym2.mem_iff.mp ha_in with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hb_in with h1 | h2
        · exact False.elim (hant_ne h1.symm)
        · rw [h2]
        · rw [h1, Sym2.eq_swap]
        · exact False.elim (hant_ne h2.symm)
    rw [he₂_eq, edgeLength_mk, circDist_antipodalVert] at hlen_ne
    exact hlen_ne rfl

/-! ### 6. Constructive Realization with Sufficiently Many Unit Edges -/

private theorem val_sum_univ {α β : Type*} [Fintype α] [Fintype β] :
    (Finset.univ : Finset (α ⊕ β)).val =
      (Finset.univ : Finset α).val.map Sum.inl + (Finset.univ : Finset β).val.map Sum.inr := by
  classical
  ext p
  have hl : (Finset.univ : Finset (α ⊕ β)).val.count p = 1 :=
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_val.mpr (Finset.mem_univ p))
  rw [hl, Multiset.count_add]
  rcases p with a | b
  · have ha : ((Finset.univ : Finset α).val.map (Sum.inl (β := β))).count (.inl a) = 1 :=
      Multiset.count_eq_one_of_mem (Multiset.Nodup.map Sum.inl_injective Finset.univ.nodup)
        (Multiset.mem_map.mpr ⟨a, Finset.mem_val.mpr (Finset.mem_univ a), rfl⟩)
    have hb : ((Finset.univ : Finset β).val.map (Sum.inr (α := α))).count (.inl a) = 0 :=
      Multiset.count_eq_zero.mpr (by simp)
    rw [ha, hb]
  · have ha : ((Finset.univ : Finset α).val.map (Sum.inl (β := β))).count (.inr b) = 0 :=
      Multiset.count_eq_zero.mpr (by simp)
    have hb : ((Finset.univ : Finset β).val.map (Sum.inr (α := α))).count (.inr b) = 1 :=
      Multiset.count_eq_one_of_mem (Multiset.Nodup.map Sum.inr_injective Finset.univ.nodup)
        (Multiset.mem_map.mpr ⟨b, Finset.mem_val.mpr (Finset.mem_univ b), rfl⟩)
    rw [ha, hb]

private def oddBlockLeft (x : ℕ) : Unit ⊕ Fin x → Fin (2 * (x + 1))
  | .inl () => ⟨0, by omega⟩
  | .inr i => ⟨2 * i.val + 1, by omega⟩

private def oddBlockRight (x : ℕ) : Unit ⊕ Fin x → Fin (2 * (x + 1))
  | .inl () => ⟨2 * x + 1, by omega⟩
  | .inr i => ⟨2 * i.val + 2, by omega⟩

private theorem injective_oddBlock (x : ℕ) :
    Function.Injective (Sum.elim (oddBlockLeft x) (oddBlockRight x)) := by
  have hcard : Fintype.card (Unit ⊕ Fin x) = x + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm]
  refine injective_sumElim_of_surjective hcard fun z ↦ ?_
  by_cases hz0 : z.val = 0
  · exact ⟨.inl (.inl ()), Fin.ext hz0.symm⟩
  · by_cases hzx : z.val = 2 * x + 1
    · exact ⟨.inr (.inl ()), Fin.ext hzx.symm⟩
    · have hz_bounds : 1 ≤ z.val ∧ z.val ≤ 2 * x := by have := z.isLt; omega
      let i : Fin x := ⟨(z.val - 1) / 2, by omega⟩
      by_cases hp : (z.val - 1) % 2 = 0
      · exact ⟨.inl (.inr i), Fin.ext (by change 2 * ((z.val - 1) / 2) + 1 = z.val; omega)⟩
      · exact ⟨.inr (.inr i), Fin.ext (by change 2 * ((z.val - 1) / 2) + 2 = z.val; omega)⟩

/-- Building block $F_x$ on $K_{2(x+1)}$ with edges $\{0, 2x + 1\}$ and $\{2i + 1, 2i + 2\}$ for
$0 \le i < x$, having linear edge-length multiset $\{1^x, 2x + 1\}$. -/
def oddBlockMatching (x : ℕ) : (SimpleGraph.completeGraph (Fin (2 * (x + 1)))).Subgraph :=
  subgraphOfDisjointPairs (oddBlockLeft x) (oddBlockRight x) (injective_oddBlock x)

/-- `oddBlockMatching x` is a perfect matching of $K_{2(x+1)}$. -/
theorem isPerfectMatching_oddBlockMatching (x : ℕ) : (oddBlockMatching x).IsPerfectMatching := by
  refine isPerfectMatching_subgraphOfDisjointPairs _ _ _ ?_
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm]

/-- Linear edge-length multiset of `oddBlockMatching x`. -/
@[simp, grind =]
theorem edgeLinearLengths_oddBlockMatching (x : ℕ) :
    edgeLinearLengths (oddBlockMatching x) = Multiset.replicate x 1 + {2 * x + 1} := by
  rw [oddBlockMatching, edgeLinearLengths_subgraphOfDisjointPairs, val_sum_univ, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  have hu : (Finset.univ : Finset Unit).val = {()} := rfl
  have hd0 : linearDist (oddBlockLeft x (.inl ())) (oddBlockRight x (.inl ())) = 2 * x + 1 := by
    rw [linearDist_eq_sub_of_le (by simp [oddBlockLeft, oddBlockRight])]
    simp [oddBlockLeft, oddBlockRight]
  have hdi : ∀ i : Fin x, linearDist (oddBlockLeft x (.inr i)) (oddBlockRight x (.inr i)) = 1 := by
    intro i
    rw [linearDist_eq_sub_of_le (by simp [oddBlockLeft, oddBlockRight])]
    simp [oddBlockLeft, oddBlockRight]
  have hconst : ((Finset.univ : Finset (Fin x)).val.map
      ((fun p ↦ linearDist (oddBlockLeft x p) (oddBlockRight x p)) ∘ Sum.inr)) =
      (Finset.univ : Finset (Fin x)).val.map (fun _ ↦ 1) :=
    Multiset.map_congr rfl fun i _ ↦ hdi i
  rw [hu, Multiset.map_singleton, Function.comp_apply, hd0, hconst, Multiset.map_const']
  change ({2 * x + 1} : Multiset ℕ) + Multiset.replicate (Finset.univ : Finset (Fin x)).card 1 = _
  rw [Finset.card_univ, Fintype.card_fin, add_comm]

private def evenPairLeft (x y : ℕ) : Bool ⊕ (Fin x ⊕ Fin y) → Fin (2 * (x + y + 2))
  | .inl false => ⟨0, by omega⟩
  | .inl true => ⟨2 * x + 1, by omega⟩
  | .inr (.inl i) => ⟨2 * i.val + 1, by omega⟩
  | .inr (.inr j) => ⟨2 * (x + 1 + j.val) + 1, by omega⟩

private def evenPairRight (x y : ℕ) : Bool ⊕ (Fin x ⊕ Fin y) → Fin (2 * (x + y + 2))
  | .inl false => ⟨2 * x + 2, by omega⟩
  | .inl true => ⟨2 * x + 2 * y + 3, by omega⟩
  | .inr (.inl i) => ⟨2 * i.val + 2, by omega⟩
  | .inr (.inr j) => ⟨2 * (x + 1 + j.val) + 2, by omega⟩

private theorem injective_evenPair (x y : ℕ) :
    Function.Injective (Sum.elim (evenPairLeft x y) (evenPairRight x y)) := by
  have hcard : Fintype.card (Bool ⊕ (Fin x ⊕ Fin y)) = x + y + 2 := by
    simp [Fintype.card_sum]; omega
  refine injective_sumElim_of_surjective hcard fun z ↦ ?_
  have hz_lt := z.isLt
  by_cases h0 : z.val = 0
  · exact ⟨.inl (.inl false), Fin.ext h0.symm⟩
  · by_cases h1 : z.val = 2 * x + 1
    · exact ⟨.inl (.inl true), Fin.ext h1.symm⟩
    · by_cases h2 : z.val = 2 * x + 2
      · exact ⟨.inr (.inl false), Fin.ext h2.symm⟩
      · by_cases h3 : z.val = 2 * x + 2 * y + 3
        · exact ⟨.inr (.inl true), Fin.ext h3.symm⟩
        · by_cases hleft : z.val ≤ 2 * x
          · let i : Fin x := ⟨(z.val - 1) / 2, by omega⟩
            by_cases hp : (z.val - 1) % 2 = 0
            · exact ⟨.inl (.inr (.inl i)),
                Fin.ext (by change 2 * ((z.val - 1) / 2) + 1 = z.val; omega)⟩
            · exact ⟨.inr (.inr (.inl i)),
                Fin.ext (by change 2 * ((z.val - 1) / 2) + 2 = z.val; omega)⟩
          · let j : Fin y := ⟨(z.val - (2 * x + 3)) / 2, by omega⟩
            by_cases hp : (z.val - (2 * x + 3)) % 2 = 0
            · exact ⟨.inl (.inr (.inr j)), Fin.ext
                (by change 2 * (x + 1 + (z.val - (2 * x + 3)) / 2) + 1 = z.val; omega)⟩
            · exact ⟨.inr (.inr (.inr j)), Fin.ext
                (by change 2 * (x + 1 + (z.val - (2 * x + 3)) / 2) + 2 = z.val; omega)⟩

/-- Building block $F_{x,y}$ on $K_{2(x+y+2)}$ with long edges $\{0, 2x + 2\}$ and
$\{2x + 1, 2x + 2y + 3\}$ together with unit-length pairs on the remaining vertices, having linear
edge-length multiset $\{1^{x+y}, 2x + 2, 2y + 2\}$. -/
def evenPairBlockMatching (x y : ℕ) :
    (SimpleGraph.completeGraph (Fin (2 * (x + y + 2)))).Subgraph :=
  subgraphOfDisjointPairs (evenPairLeft x y) (evenPairRight x y) (injective_evenPair x y)

/-- `evenPairBlockMatching x y` is a perfect matching of $K_{2(x+y+2)}$. -/
theorem isPerfectMatching_evenPairBlockMatching (x y : ℕ) :
    (evenPairBlockMatching x y).IsPerfectMatching := by
  refine isPerfectMatching_subgraphOfDisjointPairs _ _ _ ?_
  simp [Fintype.card_sum]; omega

/-- Linear edge-length multiset of `evenPairBlockMatching x y`. -/
@[simp, grind =]
theorem edgeLinearLengths_evenPairBlockMatching (x y : ℕ) :
    edgeLinearLengths (evenPairBlockMatching x y) =
      Multiset.replicate (x + y) 1 + {2 * x + 2, 2 * y + 2} := by
  rw [evenPairBlockMatching, edgeLinearLengths_subgraphOfDisjointPairs, val_sum_univ,
    Multiset.map_add, Multiset.map_map, Multiset.map_map]
  have hb : (Finset.univ : Finset Bool).val = false ::ₘ {true} := by decide
  have hdf : linearDist (evenPairLeft x y (.inl false)) (evenPairRight x y (.inl false)) =
      2 * x + 2 := by
    rw [linearDist_eq_sub_of_le (by simp [evenPairLeft, evenPairRight])]
    simp [evenPairLeft, evenPairRight]
  have hdt : linearDist (evenPairLeft x y (.inl true)) (evenPairRight x y (.inl true)) =
      2 * y + 2 := by
    rw [linearDist_eq_sub_of_le (by simp [evenPairLeft, evenPairRight]; omega)]
    simp [evenPairLeft, evenPairRight]; omega
  have hds : ∀ s : Fin x ⊕ Fin y,
      linearDist (evenPairLeft x y (.inr s)) (evenPairRight x y (.inr s)) = 1 := by
    rintro (i | j) <;> {
      rw [linearDist_eq_sub_of_le (by simp [evenPairLeft, evenPairRight])]
      simp [evenPairLeft, evenPairRight] }
  have hconst : ((Finset.univ : Finset (Fin x ⊕ Fin y)).val.map
      ((fun p ↦ linearDist (evenPairLeft x y p) (evenPairRight x y p)) ∘ Sum.inr)) =
      (Finset.univ : Finset (Fin x ⊕ Fin y)).val.map (fun _ ↦ 1) :=
    Multiset.map_congr rfl fun s _ ↦ hds s
  rw [hb, Multiset.map_cons, Multiset.map_singleton, Function.comp_apply, Function.comp_apply,
    hdf, hdt, hconst, Multiset.map_const']
  change ({2 * x + 2, 2 * y + 2} : Multiset ℕ) +
      Multiset.replicate (Finset.univ : Finset (Fin x ⊕ Fin y)).card 1 = _
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm]

private def unitDemand (L : Multiset ℕ) : ℕ :=
  ((L.filter (2 ≤ ·)).map fun j ↦ (j - 1) / 2).sum

private theorem unitDemand_cons (d : ℕ) (L : Multiset ℕ) :
    unitDemand (d ::ₘ L) = (if 2 ≤ d then (d - 1) / 2 else 0) + unitDemand L := by
  simp only [unitDemand, Multiset.filter_cons]; split_ifs <;> simp

private theorem unitDemand_add (L₁ L₂ : Multiset ℕ) :
    unitDemand (L₁ + L₂) = unitDemand L₁ + unitDemand L₂ := by
  simp [unitDemand, Multiset.filter_add]

private theorem unitDemand_replicate_one (k : ℕ) : unitDemand (Multiset.replicate k 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Multiset.replicate_succ, unitDemand_cons]; simp [ih]

private theorem exists_replicate_one_le {L : Multiset ℕ} {k : ℕ} (hk : k ≤ L.count 1) :
    ∃ L' : Multiset ℕ, L = Multiset.replicate k 1 + L' :=
  Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hk)

private theorem exists_linear_realization_of_unitDemand :
    ∀ (m : ℕ) (L : Multiset ℕ), L.card = m → (∀ d ∈ L, 1 ≤ d) →
      Even (L.filter Even).card → unitDemand L ≤ L.count 1 →
      ∃ F : (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph,
        F.IsPerfectMatching ∧ edgeLinearLengths F = L := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro L hcard hpos heven hdem
    by_cases hemp : L = 0
    · subst hemp
      have hm0 : m = 0 := by simpa using hcard.symm
      subst hm0
      exact ⟨⊥, ⟨fun x hx ↦ hx.elim, fun x ↦ x.elim0⟩, edgeLinearLengths_bot⟩
    · by_cases hex_ev : ∃ d ∈ L, Even d
      · rcases hex_ev with ⟨d₁, hd₁_mem, hd₁_ev⟩
        rcases Multiset.exists_cons_of_mem hd₁_mem with ⟨L₁, rfl⟩
        have hL₁_ev_pos : 0 < (L₁.filter Even).card := by
          have hc : ((d₁ ::ₘ L₁).filter Even).card = (L₁.filter Even).card + 1 := by
            simp [hd₁_ev]
          rcases heven with ⟨k, hk⟩; omega
        rcases Multiset.card_pos_iff_exists_mem.mp hL₁_ev_pos with ⟨d₂, hd₂_filt⟩
        have hd₂_mem : d₂ ∈ L₁ := (Multiset.mem_filter.mp hd₂_filt).1
        have hd₂_ev : Even d₂ := (Multiset.mem_filter.mp hd₂_filt).2
        rcases Multiset.exists_cons_of_mem hd₂_mem with ⟨L₂, rfl⟩
        have hd₁_ge1 : 1 ≤ d₁ := hpos d₁ (Multiset.mem_cons_self _ _)
        have hd₂_ge1 : 1 ≤ d₂ := hpos d₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        rcases hd₁_ev with ⟨x', rfl⟩
        rcases hd₂_ev with ⟨y', rfl⟩
        let x := x' - 1
        let y := y' - 1
        have hx_eq : x' + x' = 2 * x + 2 := by omega
        have hy_eq : y' + y' = 2 * y + 2 := by omega
        rw [hx_eq, hy_eq] at hcard hpos heven hdem ⊢
        have hdem_step : x + y + unitDemand L₂ ≤ L₂.count 1 := by
          rw [unitDemand_cons, unitDemand_cons, Multiset.count_cons_of_ne (by omega),
            Multiset.count_cons_of_ne (by omega)] at hdem
          have hd1 : (2 * x + 2 - 1) / 2 = x := by omega
          have hd2 : (2 * y + 2 - 1) / 2 = y := by omega
          simp only [show 2 ≤ 2 * x + 2 by omega, show 2 ≤ 2 * y + 2 by omega, ↓reduceIte,
            hd1, hd2] at hdem
          omega
        rcases exists_replicate_one_le (L := L₂) (k := x + y) (by omega) with ⟨L₃, hL₂_eq⟩
        rw [hL₂_eq] at hcard hpos heven hdem_step ⊢
        let m' := L₃.card
        have hm_eq : m = (x + y + 2) + m' := by
          simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate] at hcard
          change x + y + m' + 1 + 1 = m at hcard; omega
        have hpos₃ : ∀ d ∈ L₃, 1 ≤ d := fun d hd ↦ hpos d
          (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (.inr hd))))
        have heven₃ : Even (L₃.filter Even).card := by
          have hnot_ev1 : ¬ Even (1 : ℕ) := by decide
          have hf1 : (Multiset.replicate (x + y) 1).filter Even = 0 := by
            rw [← Multiset.card_eq_zero, card_filter_replicate]; simp [hnot_ev1]
          have hev_2x : Even (2 * x + 2) := ⟨x + 1, by ring⟩
          have hev_2y : Even (2 * y + 2) := ⟨y + 1, by ring⟩
          have hc3 : (((2 * x + 2) ::ₘ (2 * y + 2) ::ₘ
              (Multiset.replicate (x + y) 1 + L₃)).filter Even).card =
              (L₃.filter Even).card + 2 := by
            simp [hev_2x, hev_2y, hf1]
          rcases heven with ⟨k, hk⟩
          exact ⟨k - 1, by omega⟩
        have hdem₃ : unitDemand L₃ ≤ L₃.count 1 := by
          rw [unitDemand_add, unitDemand_replicate_one, zero_add, Multiset.count_add,
            Multiset.count_replicate_self] at hdem_step
          omega
        rcases ih m' (by omega) L₃ rfl hpos₃ heven₃ hdem₃ with ⟨F₃, hF₃, hL₃⟩
        have hv_eq : 2 * (x + y + 2) + 2 * m' = 2 * m := by omega
        refine ⟨castSubgraph hv_eq (concatSubgraph (evenPairBlockMatching x y) F₃),
          (isPerfectMatching_castSubgraph hv_eq).mpr
            (isPerfectMatching_concatSubgraph (isPerfectMatching_evenPairBlockMatching x y) hF₃),
          ?_⟩
        rw [edgeLinearLengths_castSubgraph, edgeLinearLengths_concatSubgraph,
          edgeLinearLengths_evenPairBlockMatching, hL₃]
        have hpair_rw : ({2 * x + 2, 2 * y + 2} : Multiset ℕ) = (2 * x + 2) ::ₘ (2 * y + 2) ::ₘ 0 :=
          rfl
        rw [hpair_rw]
        ext z
        simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_zero]
        omega
      · have hex_ev : ∀ d ∈ L, ¬ Even d := fun d hd he ↦ hex_ev ⟨d, hd, he⟩
        by_cases hex_ge3 : ∃ d ∈ L, 3 ≤ d
        · rcases hex_ge3 with ⟨d, hd_mem, hd_ge3⟩
          rcases Nat.not_even_iff_odd.mp (hex_ev d hd_mem) with ⟨x, rfl⟩
          have hx_pos : 1 ≤ x := by omega
          rcases Multiset.exists_cons_of_mem hd_mem with ⟨L₁, rfl⟩
          have hdem_step : x + unitDemand L₁ ≤ L₁.count 1 := by
            rw [unitDemand_cons, Multiset.count_cons_of_ne (by omega)] at hdem
            have hdx : (2 * x + 1 - 1) / 2 = x := by omega
            simp only [show 2 ≤ 2 * x + 1 by omega, ↓reduceIte, hdx] at hdem
            omega
          rcases exists_replicate_one_le (L := L₁) (k := x) (by omega) with ⟨L₂, hL₁_eq⟩
          rw [hL₁_eq] at hcard hpos hex_ev hdem_step ⊢
          let m' := L₂.card
          have hm_eq : m = (x + 1) + m' := by
            simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate] at hcard
            change x + m' + 1 = m at hcard; omega
          have hpos₂ : ∀ z ∈ L₂, 1 ≤ z := fun z hz ↦
            hpos z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (.inr hz)))
          have heven₂ : Even (L₂.filter Even).card := by
            have hz0 : (L₂.filter Even).card = 0 := by
              rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
              exact fun z hz ↦ hex_ev z (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (.inr hz)))
            rw [hz0]; exact Even.zero
          have hdem₂ : unitDemand L₂ ≤ L₂.count 1 := by
            rw [unitDemand_add, unitDemand_replicate_one, zero_add, Multiset.count_add,
              Multiset.count_replicate_self] at hdem_step
            omega
          rcases ih m' (by omega) L₂ rfl hpos₂ heven₂ hdem₂ with ⟨F₂, hF₂, hL₂⟩
          have hv_eq : 2 * (x + 1) + 2 * m' = 2 * m := by omega
          refine ⟨castSubgraph hv_eq (concatSubgraph (oddBlockMatching x) F₂),
            (isPerfectMatching_castSubgraph hv_eq).mpr
              (isPerfectMatching_concatSubgraph (isPerfectMatching_oddBlockMatching x) hF₂),
            ?_⟩
          rw [edgeLinearLengths_castSubgraph, edgeLinearLengths_concatSubgraph,
            edgeLinearLengths_oddBlockMatching, hL₂]
          ext z
          simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
          omega
        · push Not at hex_ge3
          rcases Multiset.exists_mem_of_ne_zero hemp with ⟨d, hd_mem⟩
          have hall1 : ∀ z ∈ L, z = 1 := fun z hz ↦ by
            have h1 := hpos z hz; have h2 := hex_ge3 z hz
            have hz_ne2 : z ≠ 2 := fun h ↦ hex_ev z hz (h ▸ ⟨1, rfl⟩)
            omega
          have hd1 : d = 1 := hall1 d hd_mem
          subst hd1
          rcases Multiset.exists_cons_of_mem hd_mem with ⟨L₁, rfl⟩
          let m' := L₁.card
          have hm_eq : m = 1 + m' := by simpa [m', Nat.add_comm] using hcard.symm
          have hL₁_rep : L₁ = Multiset.replicate m' 1 :=
            Multiset.eq_replicate.mpr ⟨rfl, fun z hz ↦ hall1 z (Multiset.mem_cons_of_mem hz)⟩
          have heven₁ : Even (L₁.filter Even).card := by
            have hnot_ev1 : ¬ Even (1 : ℕ) := by decide
            rw [hL₁_rep, card_filter_replicate]
            simp [hnot_ev1]
          have hdem₁ : unitDemand L₁ ≤ L₁.count 1 := by
            rw [hL₁_rep, unitDemand_replicate_one]; omega
          have hpos₁ : ∀ z ∈ L₁, 1 ≤ z := fun z hz ↦ hpos z (Multiset.mem_cons_of_mem hz)
          rcases ih m' (by omega) L₁ rfl hpos₁ heven₁ hdem₁ with ⟨F₁, hF₁, hL₁⟩
          have hv_eq : 2 * (0 + 1) + 2 * m' = 2 * m := by omega
          refine ⟨castSubgraph hv_eq (concatSubgraph (oddBlockMatching 0) F₁),
            (isPerfectMatching_castSubgraph hv_eq).mpr
              (isPerfectMatching_concatSubgraph (isPerfectMatching_oddBlockMatching 0) hF₁),
            ?_⟩
          rw [edgeLinearLengths_castSubgraph, edgeLinearLengths_concatSubgraph,
            edgeLinearLengths_oddBlockMatching, hL₁]; simp

private theorem unitDemand_multiplicityList (t : ℕ) (a : ℕ → ℕ) :
    unitDemand (multiplicityList t a) = ∑ j ∈ Finset.Icc 2 t, ((j - 1) / 2) * a j := by
  rw [unitDemand, multiplicityList_def, Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind]
  change (∑ j ∈ Finset.Icc 1 t,
      (((Multiset.replicate (a j) j).filter (2 ≤ ·)).map fun k ↦ (k - 1) / 2).sum) = _
  have hterm : ∀ j, (((Multiset.replicate (a j) j).filter (2 ≤ ·)).map fun k ↦ (k - 1) / 2).sum =
      if 2 ≤ j then ((j - 1) / 2) * a j else 0 := by
    intro j
    have hfilt : (Multiset.replicate (a j) j).filter (2 ≤ ·) =
        if 2 ≤ j then Multiset.replicate (a j) j else 0 := by
      induction a j with
      | zero => simp
      | succ k ih => by_cases hj : 2 ≤ j <;> simp [Multiset.replicate_succ, hj, ih]
    rw [hfilt]
    split_ifs with hj
    · rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hset : (Finset.Icc 1 t).filter (2 ≤ ·) = Finset.Icc 2 t := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hset]

/-- For $1 \le t \le n$ and $L = \{1^{a_1}, 2^{a_2}, \dots, t^{a_t}\}$ of size $n$, if
$R = \sum_{j=1}^{\lfloor t / 2 \rfloor} a_{2j}$ is even and
$S = \sum_{j=2}^t \lfloor (j - 1) / 2 \rfloor a_j \le a_1$, then $K_{2n}$ admits a perfect matching
$F$ whose linear and circular edge-length multisets both equal $L$. -/
theorem exists_isPerfectMatching_of_even_and_sum_le_one {t n : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    {a : ℕ → ℕ} (hcard : (multiplicityList t a).card = n)
    (heven : Even (∑ j ∈ Finset.Icc 1 (t / 2), a (2 * j)))
    (hsum : ∑ j ∈ Finset.Icc 2 t, ((j - 1) / 2) * a j ≤ a 1) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLinearLengths F = multiplicityList t a ∧
        edgeLengths F = multiplicityList t a := by
  have hpos : ∀ d ∈ multiplicityList t a, 1 ≤ d := fun d hd ↦ (mem_multiplicityList.mp hd).1.1
  have heven' : Even ((multiplicityList t a).filter Even).card := by
    rwa [card_filter_even_multiplicityList]
  have hdem : unitDemand (multiplicityList t a) ≤ (multiplicityList t a).count 1 := by
    rw [unitDemand_multiplicityList, count_multiplicityList]
    simp only [le_refl, ht1, and_self, ↓reduceIte]
    exact hsum
  rcases exists_linear_realization_of_unitDemand n (multiplicityList t a) hcard hpos heven' hdem
    with ⟨F, hF, hlin⟩
  refine ⟨F, hF, hlin, ?_⟩
  rw [← hlin]
  apply edgeLengths_eq_edgeLinearLengths_of_forall_le
  intro d hd
  rw [hlin, mem_multiplicityList] at hd
  have hdt := hd.1.2; omega

/-- Explicit perfect matching on $K_{70}$ constructed by concatenating
$F_{4,4}, F_{4,4}, F_2, F_2, F_{0,1}, F_{0,0}, F_{0,0}, F_{0,0}$ to realize
$L = \{1^{21}, 2^7, 4, 5^2, 10^4\}$. -/
def asymptoticExampleK70 : (SimpleGraph.completeGraph (Fin (2 * 35))).Subgraph :=
  concatEvenBlocks
    [⟨10, evenPairBlockMatching 4 4⟩, ⟨10, evenPairBlockMatching 4 4⟩,
     ⟨3, oddBlockMatching 2⟩, ⟨3, oddBlockMatching 2⟩,
     ⟨3, evenPairBlockMatching 0 1⟩, ⟨2, evenPairBlockMatching 0 0⟩,
     ⟨2, evenPairBlockMatching 0 0⟩, ⟨2, evenPairBlockMatching 0 0⟩]
    (by decide)

/-- `asymptoticExampleK70` is a perfect matching of $K_{70}$ whose linear and circular edge-length
multisets both equal $\{1^{21}, 2^7, 4, 5^2, 10^4\}$. -/
theorem asymptoticExampleK70_spec :
    asymptoticExampleK70.IsPerfectMatching ∧
      edgeLinearLengths asymptoticExampleK70 =
        Multiset.replicate 21 1 + Multiset.replicate 7 2 + {4} +
          Multiset.replicate 2 5 + Multiset.replicate 4 10 ∧
      edgeLengths asymptoticExampleK70 =
        Multiset.replicate 21 1 + Multiset.replicate 7 2 + {4} +
          Multiset.replicate 2 5 + Multiset.replicate 4 10 := by
  have hpm : asymptoticExampleK70.IsPerfectMatching := by
    refine isPerfectMatching_concatEvenBlocks (by decide) ?_
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact isPerfectMatching_evenPairBlockMatching _ _
                    | exact isPerfectMatching_oddBlockMatching _
  have hlin : edgeLinearLengths asymptoticExampleK70 =
      Multiset.replicate 21 1 + Multiset.replicate 7 2 + {4} +
        Multiset.replicate 2 5 + Multiset.replicate 4 10 := by
    rw [asymptoticExampleK70, edgeLinearLengths_concatEvenBlocks]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      edgeLinearLengths_evenPairBlockMatching, edgeLinearLengths_oddBlockMatching]
    decide
  refine ⟨hpm, hlin, ?_⟩
  rw [← hlin]
  apply edgeLengths_eq_edgeLinearLengths_of_forall_le
  rw [hlin]; decide

end Papers.arxiv_2308_16553
