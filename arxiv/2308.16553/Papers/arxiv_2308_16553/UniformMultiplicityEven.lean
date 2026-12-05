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

public import Papers.arxiv_2308_16553.UniformMultiplicity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Even-Length, Consecutive, and Near-Uniform Lists

This module formalizes in Lean with standard Lean axioms the remainder of Section 4 of Meszka,
Pasotti, and Pellegrini, *The seating couple problem in even case* (`arXiv:2308.16553`):

- Necessary and sufficient condition $s \mid n$ ($s = t$ for even $t$, $s = 4t$ for odd $t$) for
  uniform even-length lists $\{2^t, 4^t, \dots, (2n/t)^t\}$ on $K_{2n}$ ($t \ge 2$), with the
  explicit $K_{24}$ and $K_{112}$ examples.
- Necessary and sufficient condition ($t$ even or $n/t \equiv 0, 1 \pmod 4$) for uniform
  consecutive lists $\{1^t, 2^t, \dots, (n/t)^t\}$ on $K_{2n}$ whenever $t \mid n$, with the
  explicit $K_{56}$ example combining the $K_{32}$ odd example and $K_{24}$ even example.
- Explicit realizations of $\{1^2, 3^2, \dots, (n - 2)^2, n\}$ and
  $\{2^2, 4^2, \dots, (n - 1)^2, n\}$ on $K_{2n}$ for every odd $n \ge 3$.

## Main declarations

- `Papers.«arxiv-2308.16553».evenUniformList`,
  `Papers.«arxiv-2308.16553».evenUniformList_def`,
  `Papers.«arxiv-2308.16553».evenUniformList_mul_eq`
- `Papers.«arxiv-2308.16553».exists_isPerfectMatching_evenUniformList_iff`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_evenUniformList_and_eq_linear_iff`
- `Papers.«arxiv-2308.16553».evenUniformExampleK24`,
  `Papers.«arxiv-2308.16553».evenUniformExampleK24_spec`
- `Papers.«arxiv-2308.16553».evenUniformExampleK112`,
  `Papers.«arxiv-2308.16553».evenUniformExampleK112_spec`
- `Papers.«arxiv-2308.16553».exists_isPerfectMatching_consecutive_replicate_iff`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_consecutive_replicate_and_eq_linear_iff`
- `Papers.«arxiv-2308.16553».consecutiveUniformExampleK56`,
  `Papers.«arxiv-2308.16553».consecutiveUniformExampleK56_spec`
- `Papers.«arxiv-2308.16553».exists_isPerfectMatching_odd_replicate_two_add_antipodal`,
  `Papers.«arxiv-2308.16553».exists_isPerfectMatching_even_replicate_two_add_antipodal`

## Source correspondence

- Proposition 4.6 (`\label{prop:even}`, `main.tex` lines 971–1012):
  `evenUniformList`, `exists_isPerfectMatching_evenUniformList_iff`,
  `exists_isPerfectMatching_evenUniformList_and_eq_linear_iff`.
- Example 4.7 (`\label{ex:even}`, `main.tex` lines 1014–1020):
  `evenUniformExampleK24`, `evenUniformExampleK24_spec`.
- Example 4.8 (`main.tex` lines 1022–1049):
  `evenUniformExampleK112FDoublePrime`, `evenUniformExampleK112F2`,
  `evenUniformExampleK112F1`, `evenUniformExampleK112`, `evenUniformExampleK112_spec`.
- Corollary 4.9 (`\label{1234}`, `main.tex` lines 1051–1061):
  `exists_isPerfectMatching_consecutive_replicate_iff`,
  `exists_isPerfectMatching_consecutive_replicate_and_eq_linear_iff`.
- Example 4.10 (`main.tex` lines 1063–1074):
  `consecutiveUniformExampleK56`, `consecutiveUniformExampleK56_spec`.
- Proposition 4.11 (`\label{prop:4cases}`, `main.tex` lines 1078–1091):
  `exists_isPerfectMatching_odd_replicate_two_add_antipodal`,
  `exists_isPerfectMatching_even_replicate_two_add_antipodal`.

-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 0. Shared Interval, Multiset, and Scaling Helpers -/

private theorem filter_even_Icc_eq_map' (m : ℕ) :
    (Finset.Icc 1 m).filter Even =
      (Finset.Icc 1 (m / 2)).map
        ⟨(2 * ·), fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by omega) h⟩ := by
  ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map]
  refine ⟨fun ⟨⟨_, _⟩, k, hk⟩ ↦ ⟨k, ⟨by omega, by omega⟩, by change 2 * k = x; omega⟩, ?_⟩
  rintro ⟨k, ⟨_, _⟩, hkx⟩; have : 2 * k = x := hkx; exact ⟨⟨by omega, by omega⟩, k, by omega⟩

private theorem filter_odd_Icc_eq_map' (u : ℕ) :
    (Finset.Icc 1 u).filter Odd =
      (Finset.range ((u + 1) / 2)).map
        ⟨(2 * · + 1), fun a b h ↦ by have hab : 2 * a + 1 = 2 * b + 1 := h; omega⟩ := by
  ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
  refine ⟨fun ⟨⟨_, _⟩, k, hk⟩ ↦ ⟨k, by omega, by change 2 * k + 1 = x; omega⟩, ?_⟩
  rintro ⟨k, _, hkx⟩; have : 2 * k + 1 = x := hkx; exact ⟨⟨by omega, by omega⟩, k, by omega⟩

private theorem map_univ_fin_eq {k : ℕ} {f : Fin k → ℕ} (hinj : Function.Injective f)
    (S : Finset ℕ) (hiff : ∀ x, (∃ i : Fin k, f i = x) ↔ x ∈ S) :
    (Finset.univ : Finset (Fin k)).val.map f = S.val := by
  have hset : (Finset.univ : Finset (Fin k)).map ⟨f, hinj⟩ = S := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and]; exact hiff x
  rw [← hset, Finset.map_val]; rfl

private theorem univ_fin_map_succ_eq_Icc' (n : ℕ) :
    (Finset.univ : Finset (Fin n)).val.map (fun d : Fin n ↦ d.val + 1) = (Finset.Icc 1 n).val :=
  map_univ_fin_eq (fun _ _ h ↦ Fin.ext (by omega)) (Finset.Icc 1 n) fun x ↦ by
    simp only [Finset.mem_Icc]
    exact ⟨fun ⟨d, hd⟩ ↦ by have := d.isLt; omega,
      fun ⟨_, _⟩ ↦ ⟨⟨x - 1, by omega⟩, by dsimp; omega⟩⟩

private theorem nsmul_eq_bind_replicate {α : Type*} (t : ℕ) (M : Multiset α) :
    t • M = M.bind fun x ↦ Multiset.replicate t x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [← Multiset.singleton_add, smul_add, Multiset.nsmul_singleton, ih,
      Multiset.singleton_add, Multiset.cons_bind]

private theorem dvd_card_bind_replicate' (s : Finset ℕ) (t : ℕ) :
    t ∣ (s.val.bind fun x ↦ Multiset.replicate t x).card := by
  rw [Multiset.card_bind]; simp_rw [Function.comp_def, Multiset.card_replicate]
  rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]; exact dvd_mul_left t _

private theorem val_sum_univ' {α β : Type*} [Fintype α] [Fintype β] :
    (Finset.univ : Finset (α ⊕ β)).val =
      (Finset.univ : Finset α).val.map Sum.inl + (Finset.univ : Finset β).val.map Sum.inr := by
  classical
  ext p
  rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_val.mpr (Finset.mem_univ p)),
    Multiset.count_add]
  rcases p with a | b
  · rw [Multiset.count_eq_one_of_mem (Multiset.Nodup.map Sum.inl_injective Finset.univ.nodup)
        (Multiset.mem_map.mpr ⟨a, Finset.mem_val.mpr (Finset.mem_univ a), rfl⟩),
      Multiset.count_eq_zero.mpr (by simp)]
  · rw [Multiset.count_eq_zero.mpr (by simp),
      Multiset.count_eq_one_of_mem (Multiset.Nodup.map Sum.inr_injective Finset.univ.nodup)
        (Multiset.mem_map.mpr ⟨b, Finset.mem_val.mpr (Finset.mem_univ b), rfl⟩)]

private theorem map_sum_sum_unit_univ {α γ : Type*} [Fintype α] (f : (α ⊕ Unit) ⊕ α → γ) :
    ((Finset.univ : Finset ((α ⊕ Unit) ⊕ α)).val.map f) =
      (Finset.univ : Finset α).val.map (fun a ↦ f (.inl (.inl a))) +
        {f (.inl (.inr ()))} +
        (Finset.univ : Finset α).val.map (fun a ↦ f (.inr a)) := by
  have hu : (Finset.univ : Finset Unit).val = {()} := rfl
  rw [val_sum_univ', val_sum_univ']
  simp only [hu, Multiset.map_add, Multiset.map_singleton, Multiset.map_map]; rfl

private theorem map_snd_univ_prod {α β γ : Type*} [Fintype α] [Fintype β] (f : β → γ) :
    ((Finset.univ : Finset (α × β)).val.map fun p ↦ f p.2) =
      (Finset.univ : Finset β).val.bind fun y ↦ Multiset.replicate (Fintype.card α) (f y) := by
  classical
  ext x
  rw [← Finset.univ_product_univ, Multiset.count_map, Multiset.count_bind]
  change (Multiset.filter (fun p : α × β ↦ x = f p.2)
      (Finset.univ ×ˢ Finset.univ : Finset (α × β)).val).card =
    ∑ y ∈ Finset.univ, (Multiset.replicate (Fintype.card α) (f y)).count x
  rw [← Finset.filter_val, Finset.card_val]
  have hfilt : ((Finset.univ ×ˢ Finset.univ : Finset (α × β)).filter fun p ↦ x = f p.2) =
      Finset.univ ×ˢ (Finset.univ.filter fun y : β ↦ x = f y) := by ext ⟨a, b⟩; simp
  rw [hfilt, Finset.card_product, Finset.card_univ]
  simp_rw [Multiset.count_replicate, eq_comm (a := f _)]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

private theorem card_filter_replicate' {α : Type*} (p : α → Prop) [DecidablePred p]
    (m : ℕ) (x : α) :
    ((Multiset.replicate m x).filter p).card = if p x then m else 0 := by
  induction m with
  | zero => simp
  | succ m ih => by_cases hp : p x <;> simp [Multiset.replicate_succ, hp, ih]

private def scaleCastHom (q v w : ℕ) (hq : 0 < q) (hvw : q * v = w) :
    SimpleGraph.completeGraph (Fin v) →g SimpleGraph.completeGraph (Fin w) where
  toFun u := ⟨q * u.val, hvw ▸ Nat.mul_lt_mul_of_pos_left u.isLt hq⟩
  map_rel' h heq := h (Fin.ext (Nat.eq_of_mul_eq_mul_left hq (congrArg Fin.val heq)))

private theorem injective_scaleCastHom (q v w : ℕ) (hq : 0 < q) (hvw : q * v = w) :
    Function.Injective (scaleCastHom q v w hq hvw) := fun _ _ h ↦
  Fin.ext (Nat.eq_of_mul_eq_mul_left hq (congrArg Fin.val h))

private theorem edgeLinearLengths_map_scaleCastHom {q v w : ℕ} (hq : 0 < q) (hvw : q * v = w)
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    edgeLinearLengths (Γ.map (scaleCastHom q v w hq hvw)) =
      (edgeLinearLengths Γ).map (q * ·) := by
  classical
  rw [edgeLinearLengths_def, edgeLinearLengths_def, SimpleGraph.Subgraph.edgeSet_map]
  have hfin : (Set.toFinite (Sym2.map (scaleCastHom q v w hq hvw) '' Γ.edgeSet)).toFinset.val =
      (Set.toFinite Γ.edgeSet).toFinset.val.map (Sym2.map (scaleCastHom q v w hq hvw)) := by
    have hinj := Sym2.map.injective (injective_scaleCastHom q v w hq hvw)
    have hset : (Set.toFinite (Sym2.map (scaleCastHom q v w hq hvw) '' Γ.edgeSet)).toFinset =
        (Set.toFinite Γ.edgeSet).toFinset.map ⟨Sym2.map (scaleCastHom q v w hq hvw), hinj⟩ := by
      ext b; simp
    rw [hset, Finset.map_val]; rfl
  rw [hfin, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u₁ u₂ =>
    simp only [Function.comp_apply, Sym2.map_mk, edgeLinearLength_mk]
    rw [linearDist_def, linearDist_def]
    change Int.natAbs (((q * u₁.val : ℕ) : ℤ) - ((q * u₂.val : ℕ) : ℤ)) =
      q * Int.natAbs ((u₁.val : ℤ) - (u₂.val : ℤ))
    have heq : ((q * u₁.val : ℕ) : ℤ) - ((q * u₂.val : ℕ) : ℤ) =
        (q : ℤ) * ((u₁.val : ℤ) - (u₂.val : ℤ)) := by push_cast; ring
    rw [heq, Int.natAbs_mul, Int.natAbs_natCast]

private theorem verts_map_scaleCastHom {q v w : ℕ} (hq : 0 < q) (hvw : q * v = w)
    {Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph} (hspan : Γ.verts = Set.univ) :
    (Γ.map (scaleCastHom q v w hq hvw)).verts = {z : Fin w | z.val % q = 0} := by
  ext z
  change (∃ x ∈ Γ.verts, scaleCastHom q v w hq hvw x = z) ↔ z.val % q = 0
  rw [hspan]
  refine ⟨fun ⟨x, _, hxz⟩ ↦ hxz ▸ Nat.mul_mod_right q x.val, fun hz ↦ ?_⟩
  have hlt : z.val / q < v := (Nat.div_lt_iff_lt_mul hq).mpr (by have := z.isLt; nlinarith)
  refine ⟨⟨z.val / q, hlt⟩, Set.mem_univ _, Fin.ext ?_⟩
  change q * (z.val / q) = z.val; have := Nat.div_add_mod z.val q; omega

/-! ### 1. Uniform Even Edge-Length Lists (Proposition 4.6) -/

/-- The uniform even-length multiset $\{2^t, 4^t, \dots, (2n/t)^t\}$. -/
def evenUniformList (n t : ℕ) : Multiset ℕ :=
  ((Finset.Icc 1 (2 * n / t)).filter Even).val.bind fun x ↦ Multiset.replicate t x

/-- Unfolding lemma for `evenUniformList`. -/
theorem evenUniformList_def (n t : ℕ) :
    evenUniformList n t =
      ((Finset.Icc 1 (2 * n / t)).filter Even).val.bind fun x ↦ Multiset.replicate t x := by
  rfl

/-- When $n = mt$ with $t > 0$, `evenUniformList (m * t) t` consists of $t$ copies of $2j$ for
each $1 \le j \le m$. -/
theorem evenUniformList_mul_eq (m t : ℕ) (ht : 0 < t) :
    evenUniformList (m * t) t =
      (Finset.Icc 1 m).val.bind fun j ↦ Multiset.replicate t (2 * j) := by
  have hdiv : 2 * (m * t) / t = 2 * m := by
    rw [show 2 * (m * t) = (2 * m) * t by ring, Nat.mul_div_cancel _ ht]
  have hhalf : (2 * m) / 2 = m := by omega
  rw [evenUniformList_def, hdiv, filter_even_Icc_eq_map', hhalf, Finset.map_val, Multiset.bind_map]
  rfl

private theorem count_evenUniformList_mul (m t x : ℕ) (ht : 0 < t) :
    (evenUniformList (m * t) t).count x =
      if x % 2 = 0 ∧ 2 ≤ x ∧ x ≤ 2 * m then t else 0 := by
  rw [evenUniformList_mul_eq m t ht, Multiset.count_bind]
  change (∑ j ∈ Finset.Icc 1 m, (Multiset.replicate t (2 * j)).count x) = _
  simp_rw [Multiset.count_replicate]
  by_cases hx : x % 2 = 0 ∧ 2 ≤ x ∧ x ≤ 2 * m
  · have hx_mem : x / 2 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp_rw [show ∀ j, 2 * j = x ↔ j = x / 2 from fun j ↦ by omega]
    rw [Finset.sum_ite_eq' (Finset.Icc 1 m) (x / 2) (fun _ ↦ t)]; simp [hx, hx_mem]
  · simp only [hx]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    simp [show 2 * j ≠ x by intro h; exact hx ⟨by omega, by omega, by omega⟩]

private theorem edgeLengths_eq_evenUniformList_of_linear {n t : ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph}
    (hlin : edgeLinearLengths F = evenUniformList n t) (ht : 2 ≤ t) :
    edgeLengths F = evenUniformList n t := by
  rw [← hlin]
  apply edgeLengths_eq_edgeLinearLengths_of_forall_le
  intro d hd
  rw [hlin, evenUniformList_def, Multiset.mem_bind] at hd
  rcases hd with ⟨y, hy, hmem⟩
  have hy' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_val.mp hy)).1).2
  have hd_eq := Multiset.eq_of_mem_replicate hmem
  have hdiv : 2 * n / t ≤ 2 * n / 2 := Nat.div_le_div_left ht (by omega)
  omega

private def evenEvenLeft (h m : ℕ) (hm : 1 ≤ m) :
    (Fin (2 * h) × Fin (m - 1)) ⊕ (Fin h × Bool) → Fin (2 * (m * (2 * h)))
  | .inl (i, k) => ⟨(2 * i.val + 1) * m - (k.val + 1), by
      have := i.isLt; have := k.isLt; have : k.val + 1 < m := by omega
      have : (2 * i.val + 1) * m < (2 * i.val + 2) * m := by nlinarith
      have : (2 * i.val + 2) * m ≤ 2 * (m * (2 * h)) := by nlinarith
      omega⟩
  | .inr (i, false) => ⟨4 * i.val * m, by have := i.isLt; nlinarith⟩
  | .inr (i, true) => ⟨(4 * i.val + 1) * m, by have := i.isLt; nlinarith⟩

private def evenEvenRight (h m : ℕ) (hm : 1 ≤ m) :
    (Fin (2 * h) × Fin (m - 1)) ⊕ (Fin h × Bool) → Fin (2 * (m * (2 * h)))
  | .inl (i, k) => ⟨(2 * i.val + 1) * m + (k.val + 1), by
      have := i.isLt; have := k.isLt; have : k.val + 1 < m := by omega
      have : (2 * i.val + 1) * m + m = (2 * i.val + 2) * m := by ring
      have : (2 * i.val + 2) * m ≤ 2 * (m * (2 * h)) := by nlinarith
      omega⟩
  | .inr (i, false) => ⟨(4 * i.val + 2) * m, by have := i.isLt; nlinarith⟩
  | .inr (i, true) => ⟨(4 * i.val + 3) * m, by have := i.isLt; nlinarith⟩

private theorem surjective_evenEvenPairs (h m : ℕ) (hm : 1 ≤ m) :
    Function.Surjective (Sum.elim (evenEvenLeft h m hm) (evenEvenRight h m hm)) := by
  intro z
  let q := z.val / m; let r := z.val % m
  have hq_lt : q < 4 * h := (Nat.div_lt_iff_lt_mul hm).mpr (by have := z.isLt; nlinarith)
  have hr_lt : r < m := Nat.mod_lt _ hm
  have hz_eq : q * m + r = z.val := by
    have hd := Nat.div_add_mod z.val m; change m * q + r = z.val at hd; nlinarith
  by_cases hr0 : r = 0
  · let i : Fin h := ⟨q / 4, by omega⟩
    have hdm := Nat.div_add_mod q 4
    have hmod4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
    rcases hmod4 with h0 | h1 | h2 | h3
    · exact ⟨.inl (.inr (i, false)), Fin.ext (by change 4 * (q / 4) * m = z.val; nlinarith)⟩
    · exact ⟨.inl (.inr (i, true)), Fin.ext (by change (4 * (q / 4) + 1) * m = z.val; nlinarith)⟩
    · exact ⟨.inr (.inr (i, false)), Fin.ext (by change (4 * (q / 4) + 2) * m = z.val; nlinarith)⟩
    · exact ⟨.inr (.inr (i, true)), Fin.ext (by change (4 * (q / 4) + 3) * m = z.val; nlinarith)⟩
  · let i : Fin (2 * h) := ⟨q / 2, by omega⟩
    by_cases hq2 : q % 2 = 0
    · refine ⟨.inl (.inl (i, ⟨m - r - 1, by omega⟩)), Fin.ext ?_⟩
      change (2 * (q / 2) + 1) * m - (m - r - 1 + 1) = z.val
      have hq' : (2 * (q / 2) + 1) * m = q * m + m := by
        have : 2 * (q / 2) + 1 = q + 1 := by omega
        rw [this]; ring
      have hr' : m - r - 1 + 1 = m - r := by omega
      rw [hq', hr']; omega
    · refine ⟨.inr (.inl (i, ⟨r - 1, by omega⟩)), Fin.ext ?_⟩
      change (2 * (q / 2) + 1) * m + (r - 1 + 1) = z.val
      have hq' : (2 * (q / 2) + 1) * m = q * m := by
        have : 2 * (q / 2) + 1 = q := by omega
        rw [this]
      rw [hq']; omega

private def evenEvenMatching (h m : ℕ) (hm : 1 ≤ m) :
    (SimpleGraph.completeGraph (Fin (2 * (m * (2 * h))))).Subgraph :=
  have hcard : Fintype.card ((Fin (2 * h) × Fin (m - 1)) ⊕ (Fin h × Bool)) = m * (2 * h) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    zify [hm]; ring
  subgraphOfDisjointPairs (evenEvenLeft h m hm) (evenEvenRight h m hm)
    (injective_sumElim_of_surjective hcard (surjective_evenEvenPairs h m hm))

private theorem isPerfectMatching_evenEvenMatching (h m : ℕ) (hm : 1 ≤ m) :
    (evenEvenMatching h m hm).IsPerfectMatching := by
  refine isPerfectMatching_subgraphOfDisjointPairs _ _ _ ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  zify [hm]; ring

private theorem edgeLinearLengths_evenEvenMatching (h m : ℕ) (hm : 1 ≤ m) :
    edgeLinearLengths (evenEvenMatching h m hm) = evenUniformList (m * (2 * h)) (2 * h) := by
  rw [evenEvenMatching, edgeLinearLengths_subgraphOfDisjointPairs, val_sum_univ', Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  simp_rw [Function.comp_def]
  have hdist_l : ∀ p : Fin (2 * h) × Fin (m - 1),
      linearDist (evenEvenLeft h m hm (.inl p)) (evenEvenRight h m hm (.inl p)) =
        2 * (p.2.val + 1) := fun ⟨i, k⟩ ↦ by
    have hk : k.val + 1 < m := by have := k.isLt; omega
    have hkm : k.val + 1 ≤ (2 * i.val + 1) * m := le_trans hk.le (by nlinarith)
    rw [linearDist_def]; simp only [evenEvenLeft, evenEvenRight]; omega
  have hdist_r : ∀ p : Fin h × Bool,
      linearDist (evenEvenLeft h m hm (.inr p)) (evenEvenRight h m hm (.inr p)) = 2 * m := by
    rintro ⟨i, false | true⟩
    · have hle : (evenEvenLeft h m hm (.inr (i, false))).val ≤
          (evenEvenRight h m hm (.inr (i, false))).val := by
        simp only [evenEvenLeft, evenEvenRight]; nlinarith
      rw [linearDist_eq_sub_of_le hle]; simp only [evenEvenLeft, evenEvenRight]
      zify [show 4 * i.val * m ≤ (4 * i.val + 2) * m by nlinarith]; ring
    · have hle : (evenEvenLeft h m hm (.inr (i, true))).val ≤
          (evenEvenRight h m hm (.inr (i, true))).val := by
        simp only [evenEvenLeft, evenEvenRight]; nlinarith
      rw [linearDist_eq_sub_of_le hle]; simp only [evenEvenLeft, evenEvenRight]
      zify [show (4 * i.val + 1) * m ≤ (4 * i.val + 3) * m by nlinarith]; ring
  have hmap_l : ((Finset.univ : Finset (Fin (2 * h) × Fin (m - 1))).val.map
      fun p ↦ linearDist (evenEvenLeft h m hm (.inl p)) (evenEvenRight h m hm (.inl p))) =
      (Finset.Icc 1 (m - 1)).val.bind fun j ↦ Multiset.replicate (2 * h) (2 * j) := by
    rw [Multiset.map_congr rfl fun p _ ↦ hdist_l p,
      map_snd_univ_prod (α := Fin (2 * h)) (fun k : Fin (m - 1) ↦ 2 * (k.val + 1)),
      Fintype.card_fin, ← univ_fin_map_succ_eq_Icc' (m - 1), Multiset.bind_map]
  have hmap_r : ((Finset.univ : Finset (Fin h × Bool)).val.map
      fun p ↦ linearDist (evenEvenLeft h m hm (.inr p)) (evenEvenRight h m hm (.inr p))) =
      Multiset.replicate (2 * h) (2 * m) := by
    rw [Multiset.map_congr rfl fun p _ ↦ hdist_r p, Multiset.map_const']
    change Multiset.replicate (Finset.univ : Finset (Fin h × Bool)).card (2 * m) = _
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  rcases eq_or_ne h 0 with rfl | hh
  · simp [evenUniformList]
  · have hicc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hmap_l, hmap_r, evenUniformList_mul_eq m (2 * h) (by omega), hicc,
      Finset.insert_val_of_notMem hnot, Multiset.cons_bind, add_comm]

private def evenUniformFPrime : (SimpleGraph.completeGraph (Fin 24)).Subgraph :=
  subgraphOfDisjointPairs
    (![0, 1, 2, 3, 4, 9, 10, 11, 14, 17, 18, 19] : Fin 12 → Fin 24)
    ![8, 7, 6, 5, 12, 15, 16, 13, 22, 21, 20, 23]
    (by decide)

private theorem isPerfectMatching_evenUniformFPrime : evenUniformFPrime.IsPerfectMatching :=
  isPerfectMatching_subgraphOfDisjointPairs (n := 12) _ _ _ rfl

private theorem edgeLinearLengths_evenUniformFPrime :
    edgeLinearLengths evenUniformFPrime = evenUniformList 12 3 := by
  rw [evenUniformFPrime, edgeLinearLengths_subgraphOfDisjointPairs, evenUniformList_def]
  simp_rw [linearDist_def]; decide

private noncomputable def evenUniformFDoublePrime (t : ℕ) (ht_odd : Odd t) (ht3 : 3 ≤ t) :
    (SimpleGraph.completeGraph (Fin (2 * (4 * t)))).Subgraph :=
  if ht_eq : t = 3 then castSubgraph (by omega) evenUniformFPrime
  else castSubgraph (by rcases ht_odd with ⟨k, rfl⟩; omega)
    (concatSubgraph evenUniformFPrime (evenEvenMatching ((t - 3) / 2) 4 (by omega)))

private theorem isPerfectMatching_evenUniformFDoublePrime (t : ℕ) (ht_odd : Odd t) (ht3 : 3 ≤ t) :
    (evenUniformFDoublePrime t ht_odd ht3).IsPerfectMatching := by
  rw [evenUniformFDoublePrime]; split_ifs
  · exact (isPerfectMatching_castSubgraph _).mpr isPerfectMatching_evenUniformFPrime
  · exact (isPerfectMatching_castSubgraph _).mpr
      (isPerfectMatching_concatSubgraph isPerfectMatching_evenUniformFPrime
        (isPerfectMatching_evenEvenMatching ((t - 3) / 2) 4 (by omega)))

private theorem edgeLinearLengths_evenUniformFDoublePrime (t : ℕ) (ht_odd : Odd t) (ht3 : 3 ≤ t) :
    edgeLinearLengths (evenUniformFDoublePrime t ht_odd ht3) = evenUniformList (4 * t) t := by
  rw [evenUniformFDoublePrime]; split_ifs with ht_eq
  · subst ht_eq; rw [edgeLinearLengths_castSubgraph]; exact edgeLinearLengths_evenUniformFPrime
  · have hh_eq : 2 * ((t - 3) / 2) = t - 3 := by rcases ht_odd with ⟨k, rfl⟩; omega
    have hge5 : 5 ≤ t := by rcases ht_odd with ⟨k, rfl⟩; omega
    rw [edgeLinearLengths_castSubgraph, edgeLinearLengths_concatSubgraph,
      edgeLinearLengths_evenUniformFPrime, edgeLinearLengths_evenEvenMatching _ 4 (by omega)]
    ext x
    rw [Multiset.count_add, show (12 : ℕ) = 4 * 3 by rfl,
      count_evenUniformList_mul 4 3 x (by omega), hh_eq,
      count_evenUniformList_mul 4 (t - 3) x (by omega),
      count_evenUniformList_mul 4 t x (by omega)]
    split_ifs <;> omega

private def oddCaseF1Left (q t : ℕ) : Fin t × Fin 4 × Fin (q - 1) → Fin (2 * (4 * q * t))
  | (i, r, s) => ⟨(2 * i.val + 1) * 4 * q - (r.val * q + (s.val + 1)), by
      have := i.isLt; have := r.isLt; have := s.isLt; have hq2 : 2 ≤ q := by omega
      have : r.val * q ≤ 3 * q := Nat.mul_le_mul_right q (by omega)
      have : (2 * i.val + 1) * 4 * q < (2 * t) * 4 * q := by nlinarith
      have : (2 * t) * 4 * q = 2 * (4 * q * t) := by ring
      omega⟩

private def oddCaseF1Right (q t : ℕ) : Fin t × Fin 4 × Fin (q - 1) → Fin (2 * (4 * q * t))
  | (i, r, s) => ⟨(2 * i.val + 1) * 4 * q + (r.val * q + (s.val + 1)), by
      have := i.isLt; have := r.isLt; have := s.isLt
      have : r.val * q ≤ 3 * q := Nat.mul_le_mul_right q (by omega)
      have : (2 * i.val + 2) * 4 * q ≤ 2 * (4 * q * t) := by nlinarith
      have : (2 * i.val + 1) * 4 * q + 4 * q = (2 * i.val + 2) * 4 * q := by ring
      omega⟩

private theorem oddCaseF1_decomps {q t : ℕ} (p : Fin t × Fin 4 × Fin (q - 1)) :
    (oddCaseF1Left q t p).val =
        (q - (p.2.2.val + 1)) + (8 * p.1.val + (3 - p.2.1.val)) * q ∧
      (oddCaseF1Right q t p).val =
        (p.2.2.val + 1) + (8 * p.1.val + 4 + p.2.1.val) * q := by
  rcases p with ⟨i, r, s⟩; have hr := r.isLt; have hs := s.isLt
  have hrq : r.val * q ≤ 3 * q := Nat.mul_le_mul_right q (by omega)
  have h1 : r.val * q + (s.val + 1) < 4 * q := by omega
  have h4q : 4 * q ≤ (2 * i.val + 1) * 4 * q := by nlinarith
  have hl : (2 * i.val + 1) * 4 * q - (r.val * q + (s.val + 1)) =
      (q - (s.val + 1)) + (8 * i.val + (3 - r.val)) * q := by
    zify [le_trans h1.le h4q, show s.val + 1 ≤ q by omega, show r.val ≤ 3 by omega]; ring
  exact ⟨hl, by change (2 * i.val + 1) * 4 * q + (r.val * q + (s.val + 1)) = _; ring⟩

private theorem injective_oddCaseF1 {q t : ℕ} (hq : 0 < q) :
    Function.Injective (Sum.elim (oddCaseF1Left q t) (oddCaseF1Right q t)) := by
  have hmd : ∀ a₁ a₂ b₁ b₂ : ℕ, a₁ < q → a₂ < q → a₁ + b₁ * q = a₂ + b₂ * q →
      a₁ = a₂ ∧ b₁ = b₂ := fun a₁ a₂ b₁ b₂ ha₁ ha₂ heq ↦ by
    have hm := congrArg (· % q) heq
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha₁,
      Nat.mod_eq_of_lt ha₂] at hm
    have hd := congrArg (· / q) heq
    rw [Nat.add_mul_div_right _ _ hq, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt ha₁,
      Nat.div_eq_of_lt ha₂, zero_add, zero_add] at hd
    exact ⟨hm, hd⟩
  rintro (⟨i₁, r₁, s₁⟩ | ⟨i₁, r₁, s₁⟩) (⟨i₂, r₂, s₂⟩ | ⟨i₂, r₂, s₂⟩) hxy <;>
    have := s₁.isLt <;> have := s₂.isLt <;> have := r₁.isLt <;> have := r₂.isLt <;>
    have hv := congrArg Fin.val hxy
  · change (oddCaseF1Left q t (i₁, r₁, s₁)).val = (oddCaseF1Left q t (i₂, r₂, s₂)).val at hv
    rw [(oddCaseF1_decomps _).1, (oddCaseF1_decomps _).1] at hv
    obtain ⟨_, _⟩ := hmd _ _ _ _ (by omega) (by omega) hv
    exact congrArg Sum.inl (Prod.ext (Fin.ext (by omega))
      (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  · change (oddCaseF1Left q t (i₁, r₁, s₁)).val = (oddCaseF1Right q t (i₂, r₂, s₂)).val at hv
    rw [(oddCaseF1_decomps _).1, (oddCaseF1_decomps _).2] at hv
    obtain ⟨_, _⟩ := hmd _ _ _ _ (by omega) (by omega) hv; omega
  · change (oddCaseF1Right q t (i₁, r₁, s₁)).val = (oddCaseF1Left q t (i₂, r₂, s₂)).val at hv
    rw [(oddCaseF1_decomps _).2, (oddCaseF1_decomps _).1] at hv
    obtain ⟨_, _⟩ := hmd _ _ _ _ (by omega) (by omega) hv; omega
  · change (oddCaseF1Right q t (i₁, r₁, s₁)).val = (oddCaseF1Right q t (i₂, r₂, s₂)).val at hv
    rw [(oddCaseF1_decomps _).2, (oddCaseF1_decomps _).2] at hv
    obtain ⟨_, _⟩ := hmd _ _ _ _ (by omega) (by omega) hv
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega))
      (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

private theorem verts_oddCaseF1 {q t : ℕ} (hq : 0 < q) :
    (subgraphOfDisjointPairs (oddCaseF1Left q t) (oddCaseF1Right q t)
        (injective_oddCaseF1 hq)).verts =
      {z : Fin (2 * (4 * q * t)) | z.val % q ≠ 0} := by
  rw [verts_subgraphOfDisjointPairs]; ext z
  change (z ∈ Set.range (oddCaseF1Left q t) ∪ Set.range (oddCaseF1Right q t)) ↔ z.val % q ≠ 0
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩) <;> have := p.2.2.isLt
    · rw [(oddCaseF1_decomps p).1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [(oddCaseF1_decomps p).2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  · have hm_lt : z.val / q < 8 * t := (Nat.div_lt_iff_lt_mul hq).mpr (by have := z.isLt; nlinarith)
    have hrem_lt : z.val % q < q := Nat.mod_lt _ hq
    have hdiv_mod := Nat.div_add_mod z.val q
    by_cases h4 : z.val / q % 8 < 4
    · let p : Fin t × Fin 4 × Fin (q - 1) :=
        (⟨z.val / q / 8, by omega⟩, ⟨3 - z.val / q % 8, by omega⟩, ⟨q - z.val % q - 1, by omega⟩)
      refine Or.inl ⟨p, Fin.ext ?_⟩; rw [(oddCaseF1_decomps p).1]
      change (q - (q - z.val % q - 1 + 1)) +
        (8 * (z.val / q / 8) + (3 - (3 - z.val / q % 8))) * q = z.val
      have : 8 * (z.val / q / 8) + (3 - (3 - z.val / q % 8)) = z.val / q := by omega
      have : q - (q - z.val % q - 1 + 1) = z.val % q := by omega
      nlinarith
    · let p : Fin t × Fin 4 × Fin (q - 1) :=
        (⟨z.val / q / 8, by omega⟩, ⟨z.val / q % 8 - 4, by omega⟩, ⟨z.val % q - 1, by omega⟩)
      refine Or.inr ⟨p, Fin.ext ?_⟩; rw [(oddCaseF1_decomps p).2]
      change (z.val % q - 1 + 1) +
        (8 * (z.val / q / 8) + 4 + (z.val / q % 8 - 4)) * q = z.val
      have : 8 * (z.val / q / 8) + 4 + (z.val / q % 8 - 4) = z.val / q := by omega
      have : z.val % q - 1 + 1 = z.val % q := by omega
      nlinarith

private noncomputable def evenUniformOddMatching (q t : ℕ) (hq : 0 < q)
    (ht_odd : Odd t) (ht3 : 3 ≤ t) :
    (SimpleGraph.completeGraph (Fin (2 * (4 * q * t)))).Subgraph :=
  subgraphOfDisjointPairs (oddCaseF1Left q t) (oddCaseF1Right q t) (injective_oddCaseF1 hq) ⊔
    (evenUniformFDoublePrime t ht_odd ht3).map
      (scaleCastHom q (2 * (4 * t)) (2 * (4 * q * t)) hq (by ring))

private theorem evenUniformOddMatching_props (q t : ℕ) (hq : 0 < q)
    (ht_odd : Odd t) (ht3 : 3 ≤ t) :
    (evenUniformOddMatching q t hq ht_odd ht3).IsPerfectMatching ∧
      edgeLinearLengths (evenUniformOddMatching q t hq ht_odd ht3) =
        evenUniformList (4 * q * t) t := by
  let F1 := subgraphOfDisjointPairs (oddCaseF1Left q t) (oddCaseF1Right q t)
    (injective_oddCaseF1 hq)
  let F2 := (evenUniformFDoublePrime t ht_odd ht3).map
    (scaleCastHom q (2 * (4 * t)) (2 * (4 * q * t)) hq (by ring))
  have hpm_dd := isPerfectMatching_evenUniformFDoublePrime t ht_odd ht3
  have hv1 : F1.verts = {z : Fin (2 * (4 * q * t)) | z.val % q ≠ 0} := verts_oddCaseF1 hq
  have hv2 : F2.verts = {z : Fin (2 * (4 * q * t)) | z.val % q = 0} :=
    verts_map_scaleCastHom hq (by ring) hpm_dd.2.verts_eq_univ
  have hdisj_verts : Disjoint F1.verts F2.verts := by
    rw [hv1, hv2, Set.disjoint_left]; exact fun z h1 h2 ↦ h1 h2
  have hdisj : Disjoint F1 F2 := SimpleGraph.Subgraph.disjoint_verts_iff_disjoint.mp hdisj_verts
  have hpm : (evenUniformOddMatching q t hq ht_odd ht3).IsPerfectMatching := by
    refine ⟨(isMatching_subgraphOfDisjointPairs _ _ _).sup
        (hpm_dd.1.map _ (injective_scaleCastHom q _ _ hq (by ring)))
        (hdisj_verts.mono (SimpleGraph.Subgraph.support_subset_verts _)
          (SimpleGraph.Subgraph.support_subset_verts _)), fun z ↦ ?_⟩
    change z ∈ F1.verts ∪ F2.verts; rw [hv1, hv2]; exact em' (z.val % q = 0)
  have hlin1 : edgeLinearLengths F1 =
      ((Finset.Icc 1 (4 * q)).filter (¬ q ∣ ·)).val.bind
        fun j ↦ Multiset.replicate t (2 * j) := by
    dsimp [F1]; rw [edgeLinearLengths_subgraphOfDisjointPairs]
    have hdist : ∀ p : Fin t × Fin 4 × Fin (q - 1),
        linearDist (oddCaseF1Left q t p) (oddCaseF1Right q t p) =
          2 * (p.2.1.val * q + (p.2.2.val + 1)) := fun ⟨i, r, s⟩ ↦ by
      have := i.isLt; have := r.isLt; have := s.isLt
      have : r.val * q ≤ 3 * q := Nat.mul_le_mul_right q (by omega)
      have h4q : r.val * q + (s.val + 1) ≤ 4 * q := by omega
      have : r.val * q + (s.val + 1) ≤ (2 * i.val + 1) * 4 * q := le_trans h4q (by nlinarith)
      rw [linearDist_def]; simp only [oddCaseF1Left, oddCaseF1Right]; omega
    rw [Multiset.map_congr rfl fun p _ ↦ hdist p,
      map_snd_univ_prod (α := Fin t)
        (fun p : Fin 4 × Fin (q - 1) ↦ 2 * (p.1.val * q + (p.2.val + 1))),
      Fintype.card_fin]
    have hinj : Function.Injective (fun p : Fin 4 × Fin (q - 1) ↦ p.1.val * q + (p.2.val + 1)) := by
      rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
      have hs₁ := s₁.isLt; have hs₂ := s₂.isLt
      have hd : r₁.val = r₂.val := by
        have := congrArg (· / q) h; dsimp at this
        rwa [Nat.mul_comm r₁.val q, Nat.mul_comm r₂.val q, Nat.mul_add_div hq, Nat.mul_add_div hq,
          Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), add_zero, add_zero] at this
      have hm : s₁.val + 1 = s₂.val + 1 := by
        have := congrArg (· % q) h; dsimp at this
        rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact Prod.ext (Fin.ext hd) (Fin.ext (by dsimp only; omega))
    have hmap : (Finset.univ : Finset (Fin 4 × Fin (q - 1))).map
        ⟨fun p ↦ p.1.val * q + (p.2.val + 1), hinj⟩ =
        (Finset.Icc 1 (4 * q)).filter (¬ q ∣ ·) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨r, s⟩, hj⟩ ↦ ?_, fun ⟨⟨hj1, hj4q⟩, hnd⟩ ↦ ?_⟩
      · dsimp at hj; have := s.isLt; have := r.isLt
        have : r.val * q ≤ 3 * q := Nat.mul_le_mul_right q (by omega)
        have hmod : j % q = s.val + 1 := by
          rw [← hj, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        exact ⟨⟨by omega, by omega⟩, fun hq' ↦ by have := Nat.mod_eq_zero_of_dvd hq'; omega⟩
      · have hmod_pos : 0 < j % q := Nat.pos_of_ne_zero fun h0 ↦ hnd (Nat.dvd_of_mod_eq_zero h0)
        have hmod_lt : j % q < q := Nat.mod_lt _ hq
        have hj_lt : j < 4 * q := lt_of_le_of_ne hj4q fun h ↦ hnd ⟨4, by rw [h, mul_comm]⟩
        refine ⟨(⟨j / q, (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith)⟩, ⟨j % q - 1, by omega⟩), ?_⟩
        change j / q * q + (j % q - 1 + 1) = j
        have := Nat.div_add_mod j q; have hq' : j % q - 1 + 1 = j % q := by omega
        rw [hq']; nlinarith
    have hLHS : ((Finset.univ : Finset (Fin 4 × Fin (q - 1))).val.bind
        fun y ↦ Multiset.replicate t (2 * (y.1.val * q + (y.2.val + 1)))) =
        ((Finset.univ.map ⟨fun p : Fin 4 × Fin (q - 1) ↦ p.1.val * q + (p.2.val + 1),
          hinj⟩).val.bind fun j ↦ Multiset.replicate t (2 * j)) := by
      rw [Finset.map_val, Multiset.bind_map]; rfl
    rw [hLHS, hmap]; rfl
  have hlin2 : edgeLinearLengths F2 =
      ((Finset.Icc 1 (4 * q)).filter (q ∣ ·)).val.bind
        fun j ↦ Multiset.replicate t (2 * j) := by
    dsimp [F2]
    rw [edgeLinearLengths_map_scaleCastHom hq (by ring),
      edgeLinearLengths_evenUniformFDoublePrime t ht_odd ht3,
      evenUniformList_mul_eq 4 t (by omega), Multiset.map_bind]
    have hmap : (Finset.Icc 1 4).map ⟨(· * q), fun a b h ↦ by
        have h' : a * q = b * q := h; exact Nat.eq_of_mul_eq_mul_right hq h'⟩ =
        (Finset.Icc 1 (4 * q)).filter (q ∣ ·) := by
      ext j; simp only [Finset.mem_map, Finset.mem_Icc, Finset.mem_filter]
      refine ⟨fun ⟨c, ⟨_, _⟩, hc⟩ ↦ by have : c * q = j := hc; exact ⟨⟨by nlinarith,
          by nlinarith⟩, c, by nlinarith⟩,
        fun ⟨⟨_, _⟩, c, _⟩ ↦ ⟨c, ⟨by nlinarith, by nlinarith⟩, by change c * q = j; nlinarith⟩⟩
    have hcongr : ((Finset.Icc 1 4).val.bind fun c ↦
        Multiset.map (q * ·) (Multiset.replicate t (2 * c))) =
        ((Finset.Icc 1 4).val.bind fun c ↦ Multiset.replicate t (2 * (c * q))) :=
      Multiset.bind_congr fun c _ ↦ by
        rw [Multiset.map_replicate, show q * (2 * c) = 2 * (c * q) by ring]
    have hLHS : ((Finset.Icc 1 4).val.bind fun c ↦ Multiset.replicate t (2 * (c * q))) =
        ((Finset.Icc 1 4).map ⟨(· * q), fun a b h ↦ by
          have h' : a * q = b * q := h; exact Nat.eq_of_mul_eq_mul_right hq h'⟩).val.bind
          fun j ↦ Multiset.replicate t (2 * j) := by
      rw [Finset.map_val, Multiset.bind_map]; rfl
    rw [hcongr, hLHS, hmap]; rfl
  have hlin : edgeLinearLengths (evenUniformOddMatching q t hq ht_odd ht3) =
      evenUniformList (4 * q * t) t := by
    change edgeLinearLengths (F1 ⊔ F2) = evenUniformList (4 * q * t) t
    rw [edgeLinearLengths_sup_of_disjoint hdisj, hlin1, hlin2, ← Multiset.add_bind]
    have hpart : ((Finset.Icc 1 (4 * q)).filter (¬ q ∣ ·)).val +
        ((Finset.Icc 1 (4 * q)).filter (q ∣ ·)).val = (Finset.Icc 1 (4 * q)).val := by
      ext j; by_cases h : q ∣ j <;> simp [Multiset.count_add, Finset.filter_val, h]
    rw [hpart, show 4 * q * t = (4 * q) * t by ring, evenUniformList_mul_eq (4 * q) t (by omega)]
  exact ⟨hpm, hlin⟩

private theorem exists_evenUniform_and_eq_linear_of_dvd {n t : ℕ} (ht : 2 ≤ t)
    (hdvd : (if Even t then t else 4 * t) ∣ n) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = evenUniformList n t ∧
        edgeLengths F = edgeLinearLengths F := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨⊥, ⟨fun _ h ↦ h.elim, fun x ↦ x.elim0⟩, by simp [evenUniformList], by simp⟩
  · split_ifs at hdvd with hev
    · rcases hev with ⟨h, rfl⟩; rcases hdvd with ⟨m, hm⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hm; exact hn0 hm
      have hn_eq : m * (2 * h) = n := by rw [hm]; ring
      subst hn_eq
      have h2h : h + h = 2 * h := by ring
      rw [h2h] at ht ⊢
      have hlin := edgeLinearLengths_evenEvenMatching h m hm1
      have hcirc := edgeLengths_eq_evenUniformList_of_linear hlin ht
      exact ⟨evenEvenMatching h m hm1, isPerfectMatching_evenEvenMatching h m hm1, hcirc,
        hcirc.trans hlin.symm⟩
    · have ht_odd : Odd t := Nat.not_even_iff_odd.mp hev
      have ht3 : 3 ≤ t := by rcases ht_odd with ⟨u, rfl⟩; omega
      rcases hdvd with ⟨q, hq_eq⟩
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
        rw [hq0, mul_zero] at hq_eq; exact hn0 hq_eq
      have hn_eq : 4 * q * t = n := by rw [hq_eq]; ring
      subst hn_eq
      obtain ⟨hpm, hlin⟩ := evenUniformOddMatching_props q t hq_pos ht_odd ht3
      have hcirc := edgeLengths_eq_evenUniformList_of_linear hlin ht
      exact ⟨evenUniformOddMatching q t hq_pos ht_odd ht3, hpm, hcirc, hcirc.trans hlin.symm⟩

/-- For $t \ge 2$, the complete graph $K_{2n}$ admits a perfect matching whose circular edge-length
multiset is `evenUniformList n t` ($\{2^t, 4^t, \dots, (2n/t)^t\}$) if and only if $s \mid n$, where
$s = t$ if $t$ is even and $s = 4t$ otherwise. -/
theorem exists_isPerfectMatching_evenUniformList_iff {n t : ℕ} (ht : 2 ≤ t) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧ edgeLengths F = evenUniformList n t) ↔
      (if Even t then t else 4 * t) ∣ n := by
  refine ⟨fun ⟨F, hF, hL⟩ ↦ ?_, fun hdvd ↦ ?_⟩
  · have ht_dvd : t ∣ n := by
      have hcard := card_edgeLengths_of_isPerfectMatching hF
      rw [hL, evenUniformList_def] at hcard; exact hcard ▸ dvd_card_bind_replicate' _ t
    split_ifs with hev
    · exact ht_dvd
    · have hev_n : Even n := by
        have hev_card := even_card_filter_even_of_isPerfectMatching hF hL
        have hfilt : (evenUniformList n t).filter Even = evenUniformList n t :=
          Multiset.filter_eq_self.mpr fun x hx ↦ by
            rw [evenUniformList_def, Multiset.mem_bind] at hx
            rcases hx with ⟨y, hy, hrep⟩; rw [Multiset.eq_of_mem_replicate hrep]
            exact (Finset.mem_filter.mp (Finset.mem_val.mp hy)).2
        rwa [hfilt, ← hL, card_edgeLengths_of_isPerfectMatching hF] at hev_card
      by_contra hnot4t
      rcases ht_dvd with ⟨m, hm⟩; rw [Nat.mul_comm] at hm
      have ht_odd : Odd t := Nat.not_even_iff_odd.mp hev
      have hm_even : Even m := (Nat.even_mul.mp (hm ▸ hev_n)).resolve_right hev
      rcases hm_even with ⟨k, rfl⟩
      have hk_odd : Odd k := by
        by_contra hke; rcases Nat.not_odd_iff_even.mp hke with ⟨q, rfl⟩
        exact hnot4t ⟨q, by rw [hm]; ring⟩
      have hk_pos : 1 ≤ k := by rcases hk_odd with ⟨u, rfl⟩; omega
      have ht3 : 3 ≤ t := by rcases ht_odd with ⟨u, rfl⟩; omega
      let n' := k * t; have hn_eq : n = n' * 2 := by rw [hm]; ring
      let F' : (SimpleGraph.completeGraph (Fin (2 * (n' * 2)))).Subgraph :=
        castSubgraph (by rw [hn_eq]) F
      have hF' : F'.IsPerfectMatching := (isPerfectMatching_castSubgraph (by rw [hn_eq])).mpr hF
      let b : ℕ → ℕ := fun j ↦ if j ≤ k + k then t else 0
      have h2k_le : k + k ≤ n' := by nlinarith
      have hL' : edgeLengths F' =
          (Finset.Icc 1 n').val.bind fun j ↦ Multiset.replicate (b j) (j * 2) := by
        rw [edgeLengths_castSubgraph, hL, hm, evenUniformList_mul_eq (k + k) t (by omega)]
        ext x; rw [Multiset.count_bind, Multiset.count_bind]
        change (∑ j ∈ Finset.Icc 1 (k + k), (Multiset.replicate t (2 * j)).count x) =
          ∑ j ∈ Finset.Icc 1 n', (Multiset.replicate (b j) (j * 2)).count x
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right h2k_le)]
        · exact Finset.sum_congr rfl fun j hj ↦ by
            simp [b, (Finset.mem_Icc.mp hj).2, Nat.mul_comm 2 j]
        · intro j hj hjn; simp only [Finset.mem_Icc, not_and, not_le] at hjn
          have := hjn (Finset.mem_Icc.mp hj).1; simp [b, show ¬ j ≤ k + k by omega]
      rcases exists_isPerfectMatching_of_multiplicity_mul (n := n') (c := 2) (by omega) hF' hL' with
        ⟨_, a, hpm, ha_list, hb_sum⟩
      have hsum_even : Even (∑ j ∈ Finset.Icc 1 (n' / 2), (a 0 (2 * j) + a 1 (2 * j))) := by
        rw [Finset.sum_add_distrib]
        exact (even_sum_even_multiplicity_of_isPerfectMatching (hpm 0) (ha_list 0)).add
          (even_sum_even_multiplicity_of_isPerfectMatching (hpm 1) (ha_list 1))
      have hsum_pair : ∀ j ∈ Finset.Icc 1 (n' / 2), a 0 (2 * j) + a 1 (2 * j) = b (2 * j) :=
        fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hj_half⟩
          have hb_eq := hb_sum (2 * j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [(by decide : (Finset.univ : Finset (Fin 2)) = {0, 1}), Finset.sum_pair (by decide)]
            at hb_eq
          omega
      have hsum_val : (∑ j ∈ Finset.Icc 1 (n' / 2), (a 0 (2 * j) + a 1 (2 * j))) = k * t := by
        rw [Finset.sum_congr rfl hsum_pair,
          ← Finset.sum_subset (Finset.Icc_subset_Icc_right (show k ≤ n' / 2 by omega))]
        · have hterm : ∀ j ∈ Finset.Icc 1 k, b (2 * j) = t := fun j hj ↦ by
            have := (Finset.mem_Icc.mp hj).2; simp [b, show 2 * j ≤ k + k by omega]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]; simp
        · intro j hj hjn; simp only [Finset.mem_Icc, not_and, not_le] at hjn
          have := hjn (Finset.mem_Icc.mp hj).1; simp [b, show ¬ 2 * j ≤ k + k by omega]
      rw [hsum_val] at hsum_even
      exact (Nat.not_even_iff_odd.mpr (hk_odd.mul ht_odd)) hsum_even
  · rcases exists_evenUniform_and_eq_linear_of_dvd ht hdvd with ⟨F, hpm, hcirc, _⟩
    exact ⟨F, hpm, hcirc⟩

/-- Strengthened characterization for uniform even-length lists ($t \ge 2$): $K_{2n}$ admits a
perfect matching $F$ with $\ell(F) = \{2^t, 4^t, \dots, (2n/t)^t\}$ and $\ell(F) = \ell'(F)$ if and
only if $s \mid n$, where $s = t$ if $t$ is even and $s = 4t$ otherwise. -/
theorem exists_isPerfectMatching_evenUniformList_and_eq_linear_iff {n t : ℕ} (ht : 2 ≤ t) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = evenUniformList n t ∧
        edgeLengths F = edgeLinearLengths F) ↔
      (if Even t then t else 4 * t) ∣ n :=
  ⟨fun ⟨F, hF, hL, _⟩ ↦ (exists_isPerfectMatching_evenUniformList_iff ht).mp ⟨F, hF, hL⟩,
    fun hdvd ↦ exists_evenUniform_and_eq_linear_of_dvd ht hdvd⟩

/-! ### 2. Concrete Even Uniform Examples (Examples 4.7 and 4.8) -/

/-- Explicit perfect matching $F_{12,4}$ of $K_{24}$ realizing $\{2^4, 4^4, 6^4\}$. -/
def evenUniformExampleK24 : (SimpleGraph.completeGraph (Fin 24)).Subgraph :=
  subgraphOfDisjointPairs
    (![2, 1, 8, 7, 14, 13, 20, 19, 0, 3, 12, 15] : Fin 12 → Fin 24)
    ![4, 5, 10, 11, 16, 17, 22, 23, 6, 9, 18, 21]
    (by decide)

/-- `evenUniformExampleK24` is a perfect matching of $K_{24}$ whose circular and linear
edge-length multisets both equal $\{2^4, 4^4, 6^4\}$. -/
theorem evenUniformExampleK24_spec :
    evenUniformExampleK24.IsPerfectMatching ∧
      edgeLengths evenUniformExampleK24 = evenUniformList 12 4 ∧
      edgeLinearLengths evenUniformExampleK24 = evenUniformList 12 4 ∧
      evenUniformList 12 4 =
        Multiset.replicate 4 2 + Multiset.replicate 4 4 + Multiset.replicate 4 6 := by
  have hpm : evenUniformExampleK24.IsPerfectMatching :=
    isPerfectMatching_subgraphOfDisjointPairs (n := 12) _ _ _ rfl
  have hlin : edgeLinearLengths evenUniformExampleK24 = evenUniformList 12 4 := by
    rw [evenUniformExampleK24, edgeLinearLengths_subgraphOfDisjointPairs, evenUniformList_def]
    simp_rw [linearDist_def]; decide
  exact ⟨hpm, edgeLengths_eq_evenUniformList_of_linear (n := 12) (t := 4) hlin (by omega), hlin,
    by rw [evenUniformList_def]; decide⟩

/-- The intermediate matching $F'' = F' \cup (F_{16,4} + 24)$ on $K_{56}$ realizing
$\{2^7, 4^7, 6^7, 8^7\}$ used in the $K_{112}$ example. -/
def evenUniformExampleK112FDoublePrime : (SimpleGraph.completeGraph (Fin 56)).Subgraph :=
  subgraphOfDisjointPairs
    (![0, 1, 2, 3, 4, 9, 10, 11, 14, 17, 18, 19, 27, 26,
       25, 35, 34, 33, 43, 42, 41, 51, 50, 49, 24, 40, 28, 44] : Fin 28 → Fin 56)
    ![8, 7, 6, 5, 12, 15, 16, 13, 22, 21, 20, 23, 29, 30,
      31, 37, 38, 39, 45, 46, 47, 53, 54, 55, 32, 48, 36, 52]
    (by decide)

/-- The matching $F^2$ on $K_{112}$ obtained by scaling `evenUniformExampleK112FDoublePrime` by
$i \mapsto 2i$, realizing $\{4^7, 8^7, 12^7, 16^7\}$. -/
def evenUniformExampleK112F2 : (SimpleGraph.completeGraph (Fin 112)).Subgraph :=
  evenUniformExampleK112FDoublePrime.map (scaleCastHom 2 56 112 (by omega) rfl)

private def k112F1Left : Fin 28 → Fin 112 :=
  ![7, 5, 3, 1, 23, 21, 19, 17, 39, 37, 35, 33, 55, 53,
    51, 49, 71, 69, 67, 65, 87, 85, 83, 81, 103, 101, 99, 97]

private def k112F1Right : Fin 28 → Fin 112 :=
  ![9, 11, 13, 15, 25, 27, 29, 31, 41, 43, 45, 47, 57, 59,
    61, 63, 73, 75, 77, 79, 89, 91, 93, 95, 105, 107, 109, 111]

/-- The matching $F^1$ on $K_{112}$ covering the odd vertices and realizing
$\{2^7, 6^7, 10^7, 14^7\}$. -/
def evenUniformExampleK112F1 : (SimpleGraph.completeGraph (Fin 112)).Subgraph :=
  subgraphOfDisjointPairs k112F1Left k112F1Right (by decide)

/-- Explicit perfect matching $F = F^1 \cup F^2$ of $K_{112}$ realizing
$\{2^7, 4^7, 6^7, 8^7, 10^7, 12^7, 14^7, 16^7\}$. -/
def evenUniformExampleK112 : (SimpleGraph.completeGraph (Fin 112)).Subgraph :=
  evenUniformExampleK112F1 ⊔ evenUniformExampleK112F2

/-- `evenUniformExampleK112` is a perfect matching of $K_{112}$ whose circular and linear
edge-length multisets both equal $\{2^7, 4^7, 6^7, 8^7, 10^7, 12^7, 14^7, 16^7\}$, with
`F''`, `F^2`, and `F^1` realizing $\{2^7, 4^7, 6^7, 8^7\}$, $\{4^7, 8^7, 12^7, 16^7\}$, and
$\{2^7, 6^7, 10^7, 14^7\}$ respectively. -/
theorem evenUniformExampleK112_spec :
    evenUniformExampleK112.IsPerfectMatching ∧
      edgeLengths evenUniformExampleK112 = evenUniformList 56 7 ∧
      edgeLinearLengths evenUniformExampleK112 = evenUniformList 56 7 ∧
      evenUniformList 56 7 =
        Multiset.replicate 7 2 + Multiset.replicate 7 4 + Multiset.replicate 7 6 +
          Multiset.replicate 7 8 + Multiset.replicate 7 10 + Multiset.replicate 7 12 +
          Multiset.replicate 7 14 + Multiset.replicate 7 16 ∧
      edgeLinearLengths evenUniformExampleK112FDoublePrime =
        Multiset.replicate 7 2 + Multiset.replicate 7 4 +
          Multiset.replicate 7 6 + Multiset.replicate 7 8 ∧
      edgeLinearLengths evenUniformExampleK112F2 =
        Multiset.replicate 7 4 + Multiset.replicate 7 8 +
          Multiset.replicate 7 12 + Multiset.replicate 7 16 ∧
      edgeLinearLengths evenUniformExampleK112F1 =
        Multiset.replicate 7 2 + Multiset.replicate 7 6 +
          Multiset.replicate 7 10 + Multiset.replicate 7 14 := by
  have hpm_dd : evenUniformExampleK112FDoublePrime.IsPerfectMatching :=
    isPerfectMatching_subgraphOfDisjointPairs (n := 28) _ _ _ rfl
  have hlin_dd : edgeLinearLengths evenUniformExampleK112FDoublePrime =
      Multiset.replicate 7 2 + Multiset.replicate 7 4 +
        Multiset.replicate 7 6 + Multiset.replicate 7 8 := by
    rw [evenUniformExampleK112FDoublePrime, edgeLinearLengths_subgraphOfDisjointPairs]
    simp_rw [linearDist_def]; decide
  have hlin2 : edgeLinearLengths evenUniformExampleK112F2 =
      Multiset.replicate 7 4 + Multiset.replicate 7 8 +
        Multiset.replicate 7 12 + Multiset.replicate 7 16 := by
    rw [evenUniformExampleK112F2, edgeLinearLengths_map_scaleCastHom (by omega) rfl, hlin_dd]
    decide
  have hlin1 : edgeLinearLengths evenUniformExampleK112F1 =
      Multiset.replicate 7 2 + Multiset.replicate 7 6 +
        Multiset.replicate 7 10 + Multiset.replicate 7 14 := by
    rw [evenUniformExampleK112F1, edgeLinearLengths_subgraphOfDisjointPairs]
    simp_rw [linearDist_def]; decide
  have hv2 : evenUniformExampleK112F2.verts = {z : Fin 112 | z.val % 2 = 0} :=
    verts_map_scaleCastHom (by omega) rfl hpm_dd.2.verts_eq_univ
  have hv1_sub : evenUniformExampleK112F1.verts ⊆ {z : Fin 112 | z.val % 2 = 1} := by
    rw [evenUniformExampleK112F1, verts_subgraphOfDisjointPairs]
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (by decide : ∀ j : Fin 28, (k112F1Left j).val % 2 = 1) i
    · exact (by decide : ∀ j : Fin 28, (k112F1Right j).val % 2 = 1) i
  have hv1 : evenUniformExampleK112F1.verts = {z : Fin 112 | z.val % 2 = 1} := by
    refine Set.eq_of_subset_of_ncard_le hv1_sub ?_
    have hv1_card : evenUniformExampleK112F1.verts.ncard = 56 := by
      rw [evenUniformExampleK112F1,
        ncard_verts_of_isMatching (isMatching_subgraphOfDisjointPairs _ _ _),
        ncard_edgeSet_subgraphOfDisjointPairs, Fintype.card_fin]
    have hset : ({z : Fin 112 | z.val % 2 = 1} : Set (Fin 112)) =
        ↑(Finset.univ.filter fun z : Fin 112 ↦ z.val % 2 = 1) := by ext z; simp
    rw [hv1_card, hset, Set.ncard_coe_finset]; decide
  have hdisj_verts :
      Disjoint evenUniformExampleK112F1.verts evenUniformExampleK112F2.verts := by
    rw [hv1, hv2, Set.disjoint_left]
    intro z hz1 hz2; change z.val % 2 = 1 at hz1; change z.val % 2 = 0 at hz2; omega
  have hdisj : Disjoint evenUniformExampleK112F1 evenUniformExampleK112F2 :=
    SimpleGraph.Subgraph.disjoint_verts_iff_disjoint.mp hdisj_verts
  have hpm : evenUniformExampleK112.IsPerfectMatching := by
    refine ⟨(isMatching_subgraphOfDisjointPairs _ _ _).sup
        (hpm_dd.1.map _ (injective_scaleCastHom 2 56 112 (by omega) rfl))
        (hdisj_verts.mono (SimpleGraph.Subgraph.support_subset_verts _)
          (SimpleGraph.Subgraph.support_subset_verts _)), fun z ↦ ?_⟩
    change z ∈ evenUniformExampleK112F1.verts ∪ evenUniformExampleK112F2.verts
    rw [hv1, hv2]; change z.val % 2 = 1 ∨ z.val % 2 = 0; omega
  have hev_eq : evenUniformList 56 7 =
      Multiset.replicate 7 2 + Multiset.replicate 7 4 + Multiset.replicate 7 6 +
        Multiset.replicate 7 8 + Multiset.replicate 7 10 + Multiset.replicate 7 12 +
        Multiset.replicate 7 14 + Multiset.replicate 7 16 := by rw [evenUniformList_def]; decide
  have hlin : edgeLinearLengths evenUniformExampleK112 = evenUniformList 56 7 := by
    rw [evenUniformExampleK112, edgeLinearLengths_sup_of_disjoint hdisj, hlin1, hlin2, hev_eq]
    ext d; simp only [Multiset.count_add, Multiset.count_replicate]; omega
  exact ⟨hpm, edgeLengths_eq_evenUniformList_of_linear (n := 56) (t := 7) hlin (by omega), hlin,
    hev_eq, hlin_dd, hlin2, hlin1⟩

/-! ### 3. Consecutive Uniform-Multiplicity Lists (Corollary 4.9 and Example 4.10) -/

private theorem card_filter_even_consecutive (m t : ℕ) :
    (((Finset.Icc 1 m).val.bind fun x ↦ Multiset.replicate t x).filter Even).card =
      t * (m / 2) := by
  rw [Multiset.filter_bind, Multiset.card_bind]
  have heq : (Finset.Icc 1 m).val.map
      (Multiset.card ∘ fun x ↦ (Multiset.replicate t x).filter Even) =
      (Finset.Icc 1 m).val.map fun x ↦ if Even x then t else 0 :=
    Multiset.map_congr rfl fun x _ ↦ card_filter_replicate' Even t x
  rw [heq]; change (∑ x ∈ Finset.Icc 1 m, if Even x then t else 0) = t * (m / 2)
  rw [← Finset.sum_filter, filter_even_Icc_eq_map', Finset.sum_const, Finset.card_map,
    Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel, Nat.mul_comm]

private theorem edgeLengths_eq_consecutive_of_linear {n m t : ℕ} (hm : m * t = n)
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph}
    (hlin : edgeLinearLengths F = (Finset.Icc 1 m).val.bind fun x ↦ Multiset.replicate t x)
    (ht : 1 ≤ t) :
    edgeLengths F = (Finset.Icc 1 m).val.bind fun x ↦ Multiset.replicate t x := by
  rw [← hlin]; apply edgeLengths_eq_edgeLinearLengths_of_forall_le; intro d hd
  rw [hlin, Multiset.mem_bind] at hd; rcases hd with ⟨y, hy, hmem⟩
  have hym := (Finset.mem_Icc.mp (Finset.mem_val.mp hy)).2
  rcases Multiset.eq_of_mem_replicate hmem with rfl
  have hle : d ≤ m * t := by nlinarith
  omega

private theorem consecutiveMatching {n t : ℕ} (ht : t ∣ n)
    (hcond : Even t ∨ (n / t) % 4 = 0 ∨ (n / t) % 4 = 1) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = ((Finset.Icc 1 (n / t)).val.bind fun x ↦ Multiset.replicate t x) ∧
        edgeLengths F = edgeLinearLengths F := by
  by_cases ht0 : t = 0
  · subst ht0; have hn0 : n = 0 := zero_dvd_iff.mp ht; subst hn0
    exact ⟨⊥, ⟨fun _ h ↦ h.elim, fun x ↦ x.elim0⟩, by simp, by simp⟩
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    rcases ht with ⟨m, hm_eq⟩; rw [Nat.mul_comm] at hm_eq
    have hm_div : n / t = m := by rw [hm_eq, Nat.mul_div_cancel _ ht1]
    rw [hm_div] at hcond ⊢
    rcases hcond with hev_t | hm_mod
    · have ht2 : 2 ≤ t := by rcases hev_t with ⟨k, rfl⟩; omega
      let m1 := (m + 1) / 2; let m2 := m / 2
      rcases (exists_isPerfectMatching_oddUniformList_and_eq_linear_iff (n := m1 * t) ht2).mpr
          (dvd_mul_left t m1) with ⟨F1, hpm1, hcirc1, hlin1⟩
      rcases (exists_isPerfectMatching_evenUniformList_and_eq_linear_iff (n := m2 * t) ht2).mpr
          (by simp [hev_t, dvd_mul_left t m2]) with ⟨F2, hpm2, hcirc2, hlin2⟩
      have hv_eq : 2 * (m1 * t) + 2 * (m2 * t) = 2 * n := by
        rw [hm_eq]; have : m1 + m2 = m := by omega
        calc 2 * (m1 * t) + 2 * (m2 * t) = 2 * ((m1 + m2) * t) := by ring
        _ = 2 * (m * t) := by rw [this]
      let F := castSubgraph hv_eq (concatSubgraph F1 F2)
      have hpm : F.IsPerfectMatching :=
        (isPerfectMatching_castSubgraph hv_eq).mpr (isPerfectMatching_concatSubgraph hpm1 hpm2)
      have hlin_sum : edgeLinearLengths F =
          (Finset.Icc 1 m).val.bind fun x ↦ Multiset.replicate t x := by
        rw [edgeLinearLengths_castSubgraph, edgeLinearLengths_concatSubgraph, ← hlin1, ← hlin2,
          hcirc1, hcirc2, oddUniformList_mul_eq m1 t ht1, evenUniformList_mul_eq m2 t ht1]
        have h1 : ((Finset.range m1).val.bind fun j ↦ Multiset.replicate t (2 * j + 1)) =
            ((Finset.Icc 1 m).filter Odd).val.bind fun x ↦ Multiset.replicate t x := by
          rw [filter_odd_Icc_eq_map', Finset.map_val, Multiset.bind_map]; rfl
        have h2 : ((Finset.Icc 1 m2).val.bind fun j ↦ Multiset.replicate t (2 * j)) =
            ((Finset.Icc 1 m).filter Even).val.bind fun x ↦ Multiset.replicate t x := by
          rw [filter_even_Icc_eq_map', Finset.map_val, Multiset.bind_map]; rfl
        have hpart : ((Finset.Icc 1 m).filter Odd).val + ((Finset.Icc 1 m).filter Even).val =
            (Finset.Icc 1 m).val := by
          ext x; by_cases hx : Even x
          · simp [Multiset.count_add, Finset.filter_val, hx, Nat.not_odd_iff_even.mpr hx]
          · simp [Multiset.count_add, Finset.filter_val, hx, Nat.not_even_iff_odd.mp hx]
        rw [h1, h2, ← Multiset.add_bind, hpart]
      have hcirc_sum := edgeLengths_eq_consecutive_of_linear hm_eq.symm hlin_sum ht1
      exact ⟨F, hpm, hcirc_sum, hcirc_sum.trans hlin_sum.symm⟩
    · let bs : List ((k : ℕ) × (SimpleGraph.completeGraph (Fin (2 * k))).Subgraph) :=
        List.replicate t ⟨m, skolemMatching m hm_mod⟩
      have hbs_sum : (bs.map Sigma.fst).sum = n := by
        simp [bs, List.map_replicate, List.sum_replicate, smul_eq_mul, hm_eq, Nat.mul_comm]
      let F := concatEvenBlocks bs hbs_sum
      have hpm : F.IsPerfectMatching := isPerfectMatching_concatEvenBlocks hbs_sum fun b hb ↦ by
        rcases List.mem_replicate.mp hb with ⟨_, rfl⟩
        exact isPerfectMatching_skolemMatching m hm_mod
      have hlin : edgeLinearLengths F =
          (Finset.Icc 1 m).val.bind fun x ↦ Multiset.replicate t x := by
        rw [edgeLinearLengths_concatEvenBlocks, show (bs.map fun b ↦ edgeLinearLengths b.2) =
            List.replicate t (Finset.Icc 1 m).val by
          simp [bs, List.map_replicate, edgeLinearLengths_skolemMatching],
          List.sum_replicate, nsmul_eq_bind_replicate]
      have hcirc := edgeLengths_eq_consecutive_of_linear hm_eq.symm hlin ht1
      exact ⟨F, hpm, hcirc, hcirc.trans hlin.symm⟩

/-- For $t \mid n$, the complete graph $K_{2n}$ admits a perfect matching whose circular edge-length
multiset is $\{1^t, 2^t, \dots, (n / t)^t\}$ if and only if either $t$ is even or
$n / t \equiv 0, 1 \pmod 4$. -/
theorem exists_isPerfectMatching_consecutive_replicate_iff {n t : ℕ} (ht : t ∣ n) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = (Finset.Icc 1 (n / t)).val.bind fun x ↦ Multiset.replicate t x) ↔
      (Even t ∨ (n / t) % 4 = 0 ∨ (n / t) % 4 = 1) := by
  refine ⟨fun ⟨F, hF, hL⟩ ↦ ?_, fun hcond ↦ ?_⟩
  · by_cases hev_t : Even t
    · exact Or.inl hev_t
    · right
      have hev_card := even_card_filter_even_of_isPerfectMatching hF hL
      rw [card_filter_even_consecutive] at hev_card
      have hev_half : Even (n / t / 2) := (Nat.even_mul.mp hev_card).resolve_left hev_t
      rw [Nat.even_iff] at hev_half; omega
  · rcases consecutiveMatching ht hcond with ⟨F, hpm, hcirc, _⟩; exact ⟨F, hpm, hcirc⟩

/-- Strengthened characterization for uniform consecutive lists $\{1^t, 2^t, \dots, (n/t)^t\}$:
for $t \mid n$, $K_{2n}$ admits a perfect matching $F$ satisfying both
$\ell(F) = \{1^t, 2^t, \dots, (n/t)^t\}$ and $\ell(F) = \ell'(F)$ if and only if either $t$ is
even or $n / t \equiv 0, 1 \pmod 4$. -/
theorem exists_isPerfectMatching_consecutive_replicate_and_eq_linear_iff {n t : ℕ} (ht : t ∣ n) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = ((Finset.Icc 1 (n / t)).val.bind fun x ↦ Multiset.replicate t x) ∧
        edgeLengths F = edgeLinearLengths F) ↔
      (Even t ∨ (n / t) % 4 = 0 ∨ (n / t) % 4 = 1) :=
  ⟨fun ⟨F, hF, hL, _⟩ ↦
      (exists_isPerfectMatching_consecutive_replicate_iff ht).mp ⟨F, hF, hL⟩,
    fun hcond ↦ consecutiveMatching ht hcond⟩

/-- Explicit perfect matching $F \cup (F' + 32)$ on $K_{56}$ obtained by concatenating
`oddUniformExampleK32` and `evenUniformExampleK24`, realizing $\{1^4, 2^4, \dots, 7^4\}$. -/
def consecutiveUniformExampleK56 : (SimpleGraph.completeGraph (Fin (2 * 28))).Subgraph :=
  castSubgraph (by decide : 32 + 24 = 2 * 28)
    (concatSubgraph oddUniformExampleK32 evenUniformExampleK24)

/-- `consecutiveUniformExampleK56` is a perfect matching of $K_{56}$ whose circular and linear
edge-length multisets both equal $\{1^4, 2^4, 3^4, 4^4, 5^4, 6^4, 7^4\}$. -/
theorem consecutiveUniformExampleK56_spec :
    consecutiveUniformExampleK56.IsPerfectMatching ∧
      edgeLengths consecutiveUniformExampleK56 =
        ((Finset.Icc 1 7).val.bind fun x ↦ Multiset.replicate 4 x) ∧
      edgeLinearLengths consecutiveUniformExampleK56 =
        ((Finset.Icc 1 7).val.bind fun x ↦ Multiset.replicate 4 x) ∧
      ((Finset.Icc 1 7).val.bind fun x ↦ Multiset.replicate 4 x) =
        Multiset.replicate 4 1 + Multiset.replicate 4 2 + Multiset.replicate 4 3 +
          Multiset.replicate 4 4 + Multiset.replicate 4 5 + Multiset.replicate 4 6 +
          Multiset.replicate 4 7 := by
  have h32 := oddUniformExampleK32_spec; have h24 := evenUniformExampleK24_spec
  have hpm : consecutiveUniformExampleK56.IsPerfectMatching :=
    (isPerfectMatching_castSubgraph (by decide)).mpr (isPerfectMatching_concatSubgraph h32.1 h24.1)
  have hlist_eq : ((Finset.Icc 1 7).val.bind fun x ↦ Multiset.replicate 4 x) =
      Multiset.replicate 4 1 + Multiset.replicate 4 2 + Multiset.replicate 4 3 +
        Multiset.replicate 4 4 + Multiset.replicate 4 5 + Multiset.replicate 4 6 +
        Multiset.replicate 4 7 := by decide
  have hlin : edgeLinearLengths consecutiveUniformExampleK56 =
      ((Finset.Icc 1 7).val.bind fun x ↦ Multiset.replicate 4 x) := by
    rw [consecutiveUniformExampleK56, edgeLinearLengths_castSubgraph,
      edgeLinearLengths_concatSubgraph, h32.2.2.1, h24.2.2.1, h32.2.2.2, h24.2.2.2, hlist_eq]
    decide
  exact ⟨hpm, edgeLengths_eq_consecutive_of_linear (m := 7) (t := 4) rfl hlin (by omega), hlin,
    hlist_eq⟩

/-! ### 4. Two-Multiplicity Sequences with an Antipodal Edge (Proposition 4.11) -/

private theorem two_mul_nsmul_bind_replicate_two {α : Type*} (M : Multiset α) :
    M + M = M.bind fun y ↦ Multiset.replicate 2 y := by
  rw [← two_smul ℕ M, nsmul_eq_bind_replicate]

private def prop411Case1Left (k : ℕ) : (Fin k ⊕ Unit) ⊕ Fin k → Fin (2 * (2 * k + 1))
  | .inl (.inl j) => ⟨j.val, by have := j.isLt; omega⟩
  | .inl (.inr ()) => ⟨k, by omega⟩
  | .inr j => ⟨k + 1 + j.val, by have := j.isLt; omega⟩

private def prop411Case1Right (k : ℕ) : (Fin k ⊕ Unit) ⊕ Fin k → Fin (2 * (2 * k + 1))
  | .inl (.inl j) => ⟨4 * k + 1 - j.val, by have := j.isLt; omega⟩
  | .inl (.inr ()) => ⟨3 * k + 1, by omega⟩
  | .inr j => ⟨3 * k - j.val, by have := j.isLt; omega⟩

private theorem surjective_prop411Case1 (k : ℕ) :
    Function.Surjective (Sum.elim (prop411Case1Left k) (prop411Case1Right k)) := by
  intro z; have hz := z.isLt
  by_cases h1 : z.val < k
  · exact ⟨.inl (.inl (.inl ⟨z.val, h1⟩)), Fin.ext rfl⟩
  · by_cases h2 : z.val = k
    · exact ⟨.inl (.inl (.inr ())), Fin.ext h2.symm⟩
    · by_cases h3 : z.val ≤ 2 * k
      · exact ⟨.inl (.inr ⟨z.val - (k + 1), by omega⟩),
          Fin.ext (by simp only [Sum.elim_inl, prop411Case1Left]; omega)⟩
      · by_cases h4 : z.val ≤ 3 * k
        · exact ⟨.inr (.inr ⟨3 * k - z.val, by omega⟩),
            Fin.ext (by simp only [Sum.elim_inr, prop411Case1Right]; omega)⟩
        · by_cases h5 : z.val = 3 * k + 1
          · exact ⟨.inr (.inl (.inr ())), Fin.ext h5.symm⟩
          · exact ⟨.inr (.inl (.inl ⟨4 * k + 1 - z.val, by omega⟩)),
              Fin.ext (by simp only [Sum.elim_inr, prop411Case1Right]; omega)⟩

/-- For any odd $n \ge 3$, $K_{2n}$ admits a perfect matching $F$ realizing
$\{1^2, 3^2, \dots, (n - 2)^2, n\}$, given by $\{\{i, 2n - 1 - i\} : i \in [0, n - 1]\}$. -/
theorem exists_isPerfectMatching_odd_replicate_two_add_antipodal {n : ℕ}
    (hn3 : 3 ≤ n) (hn_odd : Odd n) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F =
          (((Finset.Icc 1 (n - 2)).filter Odd).val.bind fun x ↦ Multiset.replicate 2 x) + {n} := by
  rcases hn_odd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hcard : Fintype.card ((Fin k ⊕ Unit) ⊕ Fin k) = 2 * k + 1 := by
    simp [Fintype.card_sum]; omega
  have hinj : Function.Injective (Sum.elim (prop411Case1Left k) (prop411Case1Right k)) :=
    injective_sumElim_of_surjective hcard (surjective_prop411Case1 k)
  let F := subgraphOfDisjointPairs (prop411Case1Left k) (prop411Case1Right k) hinj
  refine ⟨F, isPerfectMatching_subgraphOfDisjointPairs _ _ hinj hcard, ?_⟩
  rw [edgeLengths_subgraphOfDisjointPairs, map_sum_sum_unit_univ]
  have hda : circDist (prop411Case1Left k (.inl (.inr ())))
      (prop411Case1Right k (.inl (.inr ()))) = 2 * k + 1 := by
    rw [circDist_def, linearDist_def]; simp [prop411Case1Left, prop411Case1Right]; omega
  have hdl : ∀ j : Fin k, circDist (prop411Case1Left k (.inl (.inl j)))
      (prop411Case1Right k (.inl (.inl j))) = 2 * j.val + 1 := fun j ↦ by
    have := j.isLt; rw [circDist_def, linearDist_def]
    simp [prop411Case1Left, prop411Case1Right]; omega
  have hdr : ∀ j : Fin k, circDist (prop411Case1Left k (.inr j))
      (prop411Case1Right k (.inr j)) = 2 * (k - 1 - j.val) + 1 := fun j ↦ by
    have := j.isLt; rw [circDist_def, linearDist_def]
    simp [prop411Case1Left, prop411Case1Right]; omega
  have hmap_l : ((Finset.univ : Finset (Fin k)).val.map
      fun a ↦ circDist (prop411Case1Left k (.inl (.inl a)))
        (prop411Case1Right k (.inl (.inl a)))) =
      ((Finset.Icc 1 (2 * k - 1)).filter Odd).val := by
    rw [Multiset.map_congr rfl fun j _ ↦ hdl j]
    exact map_univ_fin_eq (fun _ _ h ↦ Fin.ext (by omega))
      ((Finset.Icc 1 (2 * k - 1)).filter Odd) fun x ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨by omega, by have := j.isLt; omega⟩, j.val, by omega⟩,
          fun ⟨⟨_, hxk⟩, j, hj⟩ ↦ ⟨⟨j, by omega⟩, by dsimp; omega⟩⟩
  have hmap_r : ((Finset.univ : Finset (Fin k)).val.map
      fun a ↦ circDist (prop411Case1Left k (.inr a)) (prop411Case1Right k (.inr a))) =
      ((Finset.Icc 1 (2 * k - 1)).filter Odd).val := by
    rw [Multiset.map_congr rfl fun j _ ↦ hdr j]
    exact map_univ_fin_eq (fun a b h ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega))
      ((Finset.Icc 1 (2 * k - 1)).filter Odd) fun x ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨by omega, by omega⟩, k - 1 - j.val, by omega⟩,
          fun ⟨⟨_, hxk⟩, j, hj⟩ ↦ ⟨⟨k - 1 - j, by omega⟩, by dsimp; omega⟩⟩
  rw [hmap_l, hda, hmap_r, show 2 * k + 1 - 2 = 2 * k - 1 by omega,
    ← two_mul_nsmul_bind_replicate_two]
  ac_rfl

private def prop411Case2Left (k : ℕ) : (Fin k ⊕ Unit) ⊕ Fin k → Fin (2 * (2 * k + 1))
  | .inl (.inl j) => ⟨j.val, by have := j.isLt; omega⟩
  | .inl (.inr ()) => ⟨k, by omega⟩
  | .inr j => ⟨(2 * k + 1) + j.val, by have := j.isLt; omega⟩

private def prop411Case2Right (k : ℕ) : (Fin k ⊕ Unit) ⊕ Fin k → Fin (2 * (2 * k + 1))
  | .inl (.inl j) => ⟨2 * k - j.val, by have := j.isLt; omega⟩
  | .inl (.inr ()) => ⟨3 * k + 1, by omega⟩
  | .inr j => ⟨2 * (2 * k + 1) - 1 - j.val, by have := j.isLt; omega⟩

private theorem surjective_prop411Case2 (k : ℕ) :
    Function.Surjective (Sum.elim (prop411Case2Left k) (prop411Case2Right k)) := by
  intro z; have hz := z.isLt
  by_cases h1 : z.val < k
  · exact ⟨.inl (.inl (.inl ⟨z.val, h1⟩)), Fin.ext rfl⟩
  · by_cases h2 : z.val = k
    · exact ⟨.inl (.inl (.inr ())), Fin.ext h2.symm⟩
    · by_cases h3 : z.val ≤ 2 * k
      · exact ⟨.inr (.inl (.inl ⟨2 * k - z.val, by omega⟩)),
          Fin.ext (by simp only [Sum.elim_inr, prop411Case2Right]; omega)⟩
      · by_cases h4 : z.val < 3 * k + 1
        · exact ⟨.inl (.inr ⟨z.val - (2 * k + 1), by omega⟩),
            Fin.ext (by simp only [Sum.elim_inl, prop411Case2Left]; omega)⟩
        · by_cases h5 : z.val = 3 * k + 1
          · exact ⟨.inr (.inl (.inr ())), Fin.ext h5.symm⟩
          · exact ⟨.inr (.inr ⟨2 * (2 * k + 1) - 1 - z.val, by omega⟩),
              Fin.ext (by simp only [Sum.elim_inr, prop411Case2Right]; omega)⟩

/-- For any odd $n \ge 3$, $K_{2n}$ admits a perfect matching $F$ realizing
$\{2^2, 4^2, \dots, (n - 1)^2, n\}$, given by pairing $\{i, n - 1 - i\}$ modulo $2n$ for
$i \in [0, (n - 3)/2] \cup [n, (3n - 3)/2]$ together with $\{(n - 1)/2, (3n - 1)/2\}$. -/
theorem exists_isPerfectMatching_even_replicate_two_add_antipodal {n : ℕ}
    (hn3 : 3 ≤ n) (hn_odd : Odd n) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F =
          (((Finset.Icc 1 (n - 1)).filter Even).val.bind fun x ↦ Multiset.replicate 2 x) + {n} := by
  rcases hn_odd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hcard : Fintype.card ((Fin k ⊕ Unit) ⊕ Fin k) = 2 * k + 1 := by
    simp [Fintype.card_sum]; omega
  have hinj : Function.Injective (Sum.elim (prop411Case2Left k) (prop411Case2Right k)) :=
    injective_sumElim_of_surjective hcard (surjective_prop411Case2 k)
  let F := subgraphOfDisjointPairs (prop411Case2Left k) (prop411Case2Right k) hinj
  refine ⟨F, isPerfectMatching_subgraphOfDisjointPairs _ _ hinj hcard, ?_⟩
  have hlin : edgeLinearLengths F =
      (((Finset.Icc 1 (2 * k + 1 - 1)).filter Even).val.bind fun x ↦ Multiset.replicate 2 x) +
        {2 * k + 1} := by
    rw [edgeLinearLengths_subgraphOfDisjointPairs, map_sum_sum_unit_univ]
    have hda : linearDist (prop411Case2Left k (.inl (.inr ())))
        (prop411Case2Right k (.inl (.inr ()))) = 2 * k + 1 := by
      rw [linearDist_def]; simp [prop411Case2Left, prop411Case2Right]; omega
    have hdl : ∀ j : Fin k, linearDist (prop411Case2Left k (.inl (.inl j)))
        (prop411Case2Right k (.inl (.inl j))) = 2 * (k - j.val) := fun j ↦ by
      have := j.isLt; rw [linearDist_def]; simp [prop411Case2Left, prop411Case2Right]; omega
    have hdr : ∀ j : Fin k, linearDist (prop411Case2Left k (.inr j))
        (prop411Case2Right k (.inr j)) = 2 * (k - j.val) := fun j ↦ by
      have := j.isLt; rw [linearDist_def]; simp [prop411Case2Left, prop411Case2Right]; omega
    have hmap_ev : ((Finset.univ : Finset (Fin k)).val.map fun j ↦ 2 * (k - j.val)) =
        ((Finset.Icc 1 (2 * k)).filter Even).val :=
      map_univ_fin_eq (fun a b h ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega))
        ((Finset.Icc 1 (2 * k)).filter Even) fun x ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨by have := j.isLt; omega, by omega⟩, k - j.val, by omega⟩,
            fun ⟨⟨hx1, hxk⟩, c, hc⟩ ↦ ⟨⟨k - c, by omega⟩, by dsimp; omega⟩⟩
    rw [Multiset.map_congr rfl fun j _ ↦ hdl j, Multiset.map_congr rfl fun j _ ↦ hdr j, hda,
      hmap_ev, show 2 * k + 1 - 1 = 2 * k by omega, ← two_mul_nsmul_bind_replicate_two]
    ac_rfl
  rw [← hlin]
  apply edgeLengths_eq_edgeLinearLengths_of_forall_le
  intro d hd; rw [hlin, Multiset.mem_add] at hd
  rcases hd with hd | hd
  · rw [Multiset.mem_bind] at hd; rcases hd with ⟨y, hy, hmem⟩
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_val.mp hy)).1).2
    have := Multiset.eq_of_mem_replicate hmem; omega
  · rw [Multiset.mem_singleton] at hd; omega

end Papers.arxiv_2308_16553
