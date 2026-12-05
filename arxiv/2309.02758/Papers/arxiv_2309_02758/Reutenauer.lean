module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Maletti, Nils Oskar Nuernbergk,
   "Pumping Lemmata for Recognizable Weighted Languages over Artinian Semirings",
   arXiv:2309.02758, https://arxiv.org/abs/2309.02758, DOI:
   https://doi.org/10.4204/EPTCS.386.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02758.Defs

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Reutenauer's Infinite-Alphabet Pseudoregular Subword Theorem

Formalizes the infinite-alphabet vector-space theorem recalled in Section 5 of
Andreas Maletti and Nils Oskar Nuernbergk, *Pumping Lemmata for Recognizable Weighted Languages
over Artinian Semirings* (`arXiv:2309.02758`, Theorem 5.8, after Reutenauer [REUT80, Theorem 3]),
proved unconditionally under standard Lean axioms via exterior powers `⋀[K]^r V`.

## Main definitions

- `reutenauerBound`: explicit rank-descent length bound `N(d, r)` defined by `N(d, 0) = 1` and
  `N(d, r + 1) = (d.choose (r + 1) + 2) * N(d, r)`.

## Main results

- `reutenauer_exists_subword_isPseudoregular`: for any finite-dimensional vector space `V` over
  a field `K`, there exists `N ∈ ℕ` (depending only on `dim V`) such that for every alphabet `α`
  (not necessarily finite), every monoid homomorphism `μ : α* → End(V)`, and every word `w ∈ α*`
  with `|w| ≥ N`, there is a nonempty subword `x` of `w` such that `μ(x)` is pseudoregular.
-/

public section

namespace Papers.arxiv_2309_02758

universe u v w

private theorem freeMonoid_ext_toList {α : Type u} {u v : FreeMonoid α}
    (h : FreeMonoid.toList u = FreeMonoid.toList v) : u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

private theorem list_take_add {α : Type u} (l : List α) (a b : ℕ) :
    l.take (a + b) = l.take a ++ (l.drop a).take b := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (List.cons x) (ih a b)

/-! ### Explicit bound and exterior-power rank lemmas -/

/-- Explicit length bound for Reutenauer's Theorem 3: `reutenauerBound d 0 = 1` and
`reutenauerBound d (r + 1) = (d.choose (r + 1) + 2) * reutenauerBound d r`. -/
def reutenauerBound (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (d.choose (r + 1) + 2) * reutenauerBound d r

section ExteriorPowerHelpers

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

private theorem submodule_eq_bot_of_finrank_eq_zero {W : Type v} [AddCommGroup W] [Module K W]
    [Module.Finite K W] {p : Submodule K W} (h0 : Module.finrank K p = 0) : p = ⊥ := by
  have hsub : Subsingleton p := Module.finrank_zero_iff.mp h0
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : p) 0)

private theorem finrank_range_mul_le_left (f g : Module.End K V) :
    Module.finrank K (LinearMap.range (f * g)) ≤ Module.finrank K (LinearMap.range f) := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, rfl⟩
  rw [mul_apply_eq_comp]
  exact ⟨g x, rfl⟩

private theorem finrank_range_mul_le_right (f g : Module.End K V) :
    Module.finrank K (LinearMap.range (f * g)) ≤ Module.finrank K (LinearMap.range g) := by
  have h : LinearMap.range (f * g) = Submodule.map f (LinearMap.range g) :=
    LinearMap.range_comp g f
  rw [h]
  exact Submodule.finrank_map_le f (LinearMap.range g)

/-- The `r`-th exterior power of a linear endomorphism `f` has image dimension
`Nat.choose (finrank (range f)) r`. -/
private theorem finrank_range_exteriorPower_map (r : ℕ) (f : Module.End K V) :
    Module.finrank K (LinearMap.range (exteriorPower.map r f)) =
      (Module.finrank K (LinearMap.range f)).choose r := by
  have hcomp : exteriorPower.map r f =
      (exteriorPower.map r (LinearMap.range f).subtype).comp
        (exteriorPower.map r f.rangeRestrict) := by
    rw [← exteriorPower.map_comp, LinearMap.subtype_comp_rangeRestrict]
  have hsurj : Function.Surjective (exteriorPower.map r f.rangeRestrict) :=
    exteriorPower.map_surjective (LinearMap.surjective_rangeRestrict f)
  have hinj : Function.Injective (exteriorPower.map r (LinearMap.range f).subtype) :=
    exteriorPower.map_injective_field (Submodule.injective_subtype _)
  have hrng : LinearMap.range (exteriorPower.map r f) =
      LinearMap.range (exteriorPower.map r (LinearMap.range f).subtype) := by
    rw [hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
  rw [hrng]
  have e : ⋀[K]^r (LinearMap.range f) ≃ₗ[K]
      LinearMap.range (exteriorPower.map r (LinearMap.range f).subtype) :=
    LinearEquiv.ofInjective _ hinj
  rw [← e.finrank_eq, exteriorPower.finrank_eq]

private theorem exteriorPower_map_eq_zero_of_finrank_lt {r : ℕ} {f : Module.End K V}
    (hlt : Module.finrank K (LinearMap.range f) < r) :
    exteriorPower.map r f = 0 := by
  have h0 : Module.finrank K (LinearMap.range (exteriorPower.map r f)) = 0 := by
    rw [finrank_range_exteriorPower_map, Nat.choose_eq_zero_of_lt hlt]
  have hbot : LinearMap.range (exteriorPower.map r f) = ⊥ :=
    submodule_eq_bot_of_finrank_eq_zero h0
  refine LinearMap.ext fun x ↦ ?_
  have hx : exteriorPower.map r f x ∈ (⊥ : Submodule K (⋀[K]^r V)) := by
    rw [← hbot]; exact ⟨x, rfl⟩
  simpa using hx

private theorem exteriorPower_map_sq_eq_zero_of_not_isPseudoregular {r : ℕ} {f : Module.End K V}
    (hr : Module.finrank K (LinearMap.range f) = r) (hnot : ¬ IsPseudoregular f) :
    (exteriorPower.map r f) * (exteriorPower.map r f) = 0 := by
  have hle : LinearMap.range (f ^ 2) ≤ LinearMap.range f := by
    rintro _ ⟨x, rfl⟩
    rw [sq, mul_apply_eq_comp]
    exact ⟨f x, rfl⟩
  have hlt : LinearMap.range (f ^ 2) < LinearMap.range f := by
    refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
    rw [isPseudoregular_iff]
    exact heq.symm
  have hflt : Module.finrank K (LinearMap.range (f ^ 2)) < r := by
    rw [← hr]
    exact Submodule.finrank_lt_finrank_of_lt hlt
  have hmul : (exteriorPower.map r f) * (exteriorPower.map r f) = exteriorPower.map r (f ^ 2) := by
    rw [sq]
    exact (exteriorPower.map_comp f f).symm
  rw [hmul]
  exact exteriorPower_map_eq_zero_of_finrank_lt hflt

/-- Rank-one factorization: any endomorphism `T` of a finite-dimensional space `W` with
`finrank (range T) = 1` has the form `T x = φ x • v` for nonzero `v ∈ W` and `φ ∈ W∨`. -/
private theorem exists_rank_one_factor {W : Type v} [AddCommGroup W] [Module K W]
    [Module.Finite K W] (T : Module.End K W)
    (h1 : Module.finrank K (LinearMap.range T) = 1) :
    ∃ (v : W) (φ : Module.Dual K W), v ≠ 0 ∧ φ ≠ 0 ∧ ∀ x : W, T x = φ x • v := by
  classical
  let b := Module.finBasisOfFinrankEq K (LinearMap.range T) h1
  let w : LinearMap.range T := b 0
  have hw0 : w ≠ 0 := b.ne_zero 0
  have hw_span : ∀ u : LinearMap.range T, ∃ c : K, c • w = u := fun u ↦
    ⟨b.repr u 0, by simpa [w] using b.sum_repr u⟩
  have hv0 : w.1 ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  have hex : ∀ x : W, ∃ c : K, c • w.1 = T x := by
    intro x
    obtain ⟨c, hc⟩ := hw_span ⟨T x, ⟨x, rfl⟩⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  let φFun : W → K := fun x ↦ (hex x).choose
  have hφ_spec : ∀ x : W, φFun x • w.1 = T x := fun x ↦ (hex x).choose_spec
  let φ : Module.Dual K W :=
    { toFun := φFun
      map_add' := fun x y ↦ by
        apply smul_left_injective K hv0
        dsimp only
        rw [add_smul, hφ_spec, hφ_spec, hφ_spec, map_add]
      map_smul' := fun c x ↦ by
        apply smul_left_injective K hv0
        dsimp only
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul, hφ_spec, map_smul] }
  have hφ0 : φ ≠ 0 := by
    intro h0
    rcases w.2 with ⟨x, hx⟩
    have hTx : T x = 0 := by
      rw [← hφ_spec x]
      have : φ x = 0 := by simp [h0]
      change φ x • w.1 = 0
      rw [this, zero_smul]
    exact hv0 (hx.symm.trans hTx)
  exact ⟨w.1, φ, hv0, hφ0, fun x ↦ (hφ_spec x).symm⟩

/-- Contiguous product `B i * B (i + 1) * ⋯ * B (i + k)` of endomorphisms indexed by `Fin L`. -/
private def blockProd {L : ℕ} (B : Fin L → Module.End K V) :
    ∀ (i k : ℕ), i + k < L → Module.End K V
  | i, 0, h => B ⟨i, h⟩
  | i, k + 1, h => blockProd B i k (by omega) * B ⟨i + k + 1, by omega⟩

omit [Module.Finite K V] in
private theorem exteriorPower_blockProd_apply {r L : ℕ} {B : Fin L → Module.End K V}
    {v : Fin L → ⋀[K]^r V} {φ : Fin L → Module.Dual K (⋀[K]^r V)}
    (hT : ∀ t : Fin L, ∀ x : ⋀[K]^r V, exteriorPower.map r (B t) x = φ t x • v t)
    (i k : ℕ) (h : i + k < L) :
    ∃ c : K,
      (k = 0 → c = 1) ∧
      (∀ (hk : k = 1), c = φ ⟨i, by omega⟩ (v ⟨i + 1, by omega⟩)) ∧
      ∀ x : ⋀[K]^r V,
        exteriorPower.map r (blockProd B i k h) x =
          (c * φ ⟨i + k, h⟩ x) • v ⟨i, by omega⟩ := by
  induction k with
  | zero =>
    refine ⟨1, fun _ ↦ rfl, fun hk ↦ by omega, fun x ↦ ?_⟩
    simp only [blockProd, one_mul]
    exact hT ⟨i, h⟩ x
  | succ k ih =>
    obtain ⟨c, hc0, _, hQ⟩ := ih (by omega)
    refine ⟨c * φ ⟨i + k, by omega⟩ (v ⟨i + k + 1, by omega⟩), fun hk ↦ by omega, ?_, fun x ↦ ?_⟩
    · intro hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [hc0 rfl, one_mul, Nat.add_zero]
    · have hcomp : exteriorPower.map r (blockProd B i (k + 1) h) =
          (exteriorPower.map r (blockProd B i k (by omega))).comp
            (exteriorPower.map r (B ⟨i + k + 1, by omega⟩)) := by
        simp only [blockProd]
        exact exteriorPower.map_comp _ _
      rw [hcomp, LinearMap.comp_apply, hT ⟨i + k + 1, by omega⟩ x, map_smul,
        hQ (v ⟨i + k + 1, by omega⟩), smul_smul]
      have hidx : (⟨i + k + 1, by omega⟩ : Fin L) = ⟨i + (k + 1), h⟩ :=
        Fin.ext (by change i + k + 1 = i + (k + 1); omega)
      rw [hidx]
      congr 1
      ring

/-- Single-rank core lemma: there cannot exist `L = d.choose r + 2` endomorphisms of `V`
(`dim V = d`) whose every contiguous nonempty product has rank `r` and fails to be
pseudoregular. -/
private theorem single_rank_contradiction {d r : ℕ} (hd : Module.finrank K V = d)
    (B : Fin (d.choose r + 2) → Module.End K V)
    (hrank : ∀ (i k : ℕ) (h : i + k < d.choose r + 2),
      Module.finrank K (LinearMap.range (blockProd B i k h)) = r)
    (hnot : ∀ (i k : ℕ) (h : i + k < d.choose r + 2),
      ¬ IsPseudoregular (blockProd B i k h)) : False := by
  classical
  let L := d.choose r + 2
  have hfac : ∀ t : Fin L,
      ∃ (v : ⋀[K]^r V) (φ : Module.Dual K (⋀[K]^r V)),
        v ≠ 0 ∧ φ ≠ 0 ∧ ∀ x, exteriorPower.map r (B t) x = φ x • v := by
    intro t
    have h1 : Module.finrank K (LinearMap.range (exteriorPower.map r (B t))) = 1 := by
      have hbt : B t = blockProd B t.val 0 (by omega) := rfl
      rw [finrank_range_exteriorPower_map, hbt, hrank t.val 0 (by omega), Nat.choose_self]
    exact exists_rank_one_factor (exteriorPower.map r (B t)) h1
  let v : Fin L → ⋀[K]^r V := fun t ↦ (hfac t).choose
  let φ : Fin L → Module.Dual K (⋀[K]^r V) := fun t ↦ (hfac t).choose_spec.choose
  have hv0 : ∀ t, v t ≠ 0 := fun t ↦ (hfac t).choose_spec.choose_spec.1
  have hφ0 : ∀ t, φ t ≠ 0 := fun t ↦ (hfac t).choose_spec.choose_spec.2.1
  have hT : ∀ t x, exteriorPower.map r (B t) x = φ t x • v t :=
    fun t ↦ (hfac t).choose_spec.choose_spec.2.2
  have hadj : ∀ (i : ℕ) (hi : i + 1 < L), φ ⟨i, by omega⟩ (v ⟨i + 1, hi⟩) ≠ 0 := by
    intro i hi hzero
    obtain ⟨c, _, hc1, hQ⟩ := exteriorPower_blockProd_apply hT i 1 hi
    have hc0 : c = 0 := by rw [hc1 rfl, hzero]
    have hQ0 : exteriorPower.map r (blockProd B i 1 hi) = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      rw [hQ x, hc0, zero_mul, zero_smul]
      rfl
    have hfin1 :
        Module.finrank K (LinearMap.range (exteriorPower.map r (blockProd B i 1 hi))) = 1 := by
      rw [finrank_range_exteriorPower_map, hrank i 1 hi, Nat.choose_self]
    rw [hQ0, LinearMap.range_zero, finrank_bot] at hfin1
    omega
  have htri : ∀ (i j : Fin L), i ≤ j → φ j (v i) = 0 := by
    intro i j hij
    let k := j.val - i.val
    have hik : i.val + k < L := by omega
    have hj_eq : (⟨i.val + k, hik⟩ : Fin L) = j := Fin.ext (by dsimp [k]; omega)
    obtain ⟨c, _, _, hQ⟩ := exteriorPower_blockProd_apply hT i.val k hik
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hQ0 : exteriorPower.map r (blockProd B i.val k hik) = 0 := by
        refine LinearMap.ext fun x ↦ ?_
        rw [hQ x, hc0, zero_mul, zero_smul]
        rfl
      have hfin1 : Module.finrank K
          (LinearMap.range (exteriorPower.map r (blockProd B i.val k hik))) = 1 := by
        rw [finrank_range_exteriorPower_map, hrank i.val k hik, Nat.choose_self]
      rw [hQ0, LinearMap.range_zero, finrank_bot] at hfin1
      omega
    have hsq0 : (exteriorPower.map r (blockProd B i.val k hik)) *
        (exteriorPower.map r (blockProd B i.val k hik)) = 0 :=
      exteriorPower_map_sq_eq_zero_of_not_isPseudoregular (hrank i.val k hik) (hnot i.val k hik)
    have hex_x : ∃ x : ⋀[K]^r V, φ j x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hφ0 j (LinearMap.ext hall)
    rcases hex_x with ⟨x, hx⟩
    have heval : exteriorPower.map r (blockProd B i.val k hik)
        (exteriorPower.map r (blockProd B i.val k hik) x) = 0 := by
      have := LinearMap.congr_fun hsq0 x
      simpa [mul_apply_eq_comp] using this
    rw [hQ x, map_smul, hQ (v i), hj_eq, smul_smul] at heval
    have hcoeff : (c * φ j x) * (c * φ j (v i)) = 0 := by
      by_contra hne
      exact hv0 i ((smul_eq_zero.mp heval).resolve_left hne)
    rcases mul_eq_zero.mp hcoeff with h1 | h2
    · exact ((mul_eq_zero.mp h1).resolve_left hc_ne |> hx).elim
    · exact (mul_eq_zero.mp h2).resolve_left hc_ne
  let wVec : Fin (d.choose r + 1) → ⋀[K]^r V := fun m ↦ v ⟨m.val + 1, by omega⟩
  have hli : LinearIndependent K wVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hsupp : (Finset.univ.filter fun m : Fin (d.choose r + 1) ↦ g m ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      intro m
      by_contra hgm
      have hmem : m ∈ Finset.univ.filter fun t : Fin (d.choose r + 1) ↦ g t ≠ 0 := by
        simp [hgm]
      rw [hempty] at hmem
      exact Finset.notMem_empty m hmem
    let m₀ := (Finset.univ.filter fun m : Fin (d.choose r + 1) ↦ g m ≠ 0).max' hsupp
    have hm₀_mem : m₀ ∈ Finset.univ.filter fun m : Fin (d.choose r + 1) ↦ g m ≠ 0 :=
      Finset.max'_mem _ hsupp
    have hgm₀ : g m₀ ≠ 0 := (Finset.mem_filter.mp hm₀_mem).2
    have h0 : φ ⟨m₀.val, by omega⟩ (∑ m : Fin (d.choose r + 1), g m • wVec m) = 0 := by
      rw [hg, map_zero]
    rw [map_sum] at h0
    have hsum_single :
        (∑ m : Fin (d.choose r + 1), φ ⟨m₀.val, by omega⟩ (g m • wVec m)) =
          g m₀ * φ ⟨m₀.val, by omega⟩ (v ⟨m₀.val + 1, by omega⟩) := by
      rw [Finset.sum_eq_single m₀]
      · simp [wVec]
      · intro m _ hm_ne
        rw [map_smul, smul_eq_mul]
        by_cases hlt : m < m₀
        · have hle : (⟨m.val + 1, by omega⟩ : Fin L) ≤ ⟨m₀.val, by omega⟩ :=
            Fin.mk_le_mk.mpr (by omega)
          rw [htri ⟨m.val + 1, by omega⟩ ⟨m₀.val, by omega⟩ hle, mul_zero]
        · have hgm0 : g m = 0 := by
            by_contra hgm_ne
            have hmem : m ∈ Finset.univ.filter fun t : Fin (d.choose r + 1) ↦ g t ≠ 0 := by
              simp [hgm_ne]
            have hle_m₀ := Finset.le_max' _ m hmem
            have : m < m₀ := lt_of_le_of_ne hle_m₀ hm_ne
            exact hlt this
          rw [hgm0, zero_mul]
      · intro hnotMem
        exact (hnotMem (Finset.mem_univ m₀)).elim
    rw [hsum_single] at h0
    have hprod_ne : g m₀ * φ ⟨m₀.val, by omega⟩ (v ⟨m₀.val + 1, by omega⟩) ≠ 0 :=
      mul_ne_zero hgm₀ (hadj m₀.val (by omega))
    exact hprod_ne h0
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, exteriorPower.finrank_eq, hd] at hcard
  omega

/-! ### List-slicing helpers on `FreeMonoid` -/

private theorem map_isSubword {α β : Type*} (φ : FreeMonoid α →* FreeMonoid β)
    {x w : FreeMonoid α} (h : IsSubword x w) : IsSubword (φ x) (φ w) := by
  rw [isSubword_iff] at h ⊢
  rcases h with ⟨u, v, rfl⟩
  exact ⟨φ u, φ v, by rw [map_mul, map_mul]⟩

omit [Module.Finite K V] in
private theorem blockProd_eq_mu_slice {α : Type w} (μ : FreeMonoid α →* Module.End K V)
    (w : FreeMonoid α) {L : ℕ} (hL : L ≤ wordLength w) :
    ∀ (i k : ℕ) (h : i + k < L),
      blockProd (fun t : Fin L ↦ μ (FreeMonoid.of ((FreeMonoid.toList w)[t.val]'(by
        have hlen : L ≤ (FreeMonoid.toList w).length := by rwa [← wordLength_eq]
        omega)))) i k h =
        μ (FreeMonoid.ofList (((FreeMonoid.toList w).drop i).take (k + 1))) := by
  intro i k
  induction k with
  | zero =>
    intro h
    have hi : i < (FreeMonoid.toList w).length := by
      have hlen : L ≤ (FreeMonoid.toList w).length := by rwa [← wordLength_eq]
      omega
    simp only [blockProd]
    congr 1
    apply freeMonoid_ext_toList
    simp only [FreeMonoid.toList_of]
    exact (List.take_one_drop_eq_of_lt_length hi).symm
  | succ k ih =>
    intro h
    have hik : i + k + 1 < (FreeMonoid.toList w).length := by
      have hlen : L ≤ (FreeMonoid.toList w).length := by rwa [← wordLength_eq]
      omega
    simp only [blockProd]
    rw [ih (by omega), ← map_mul]
    congr 1
    apply freeMonoid_ext_toList
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of]
    have hlen : k + 1 < ((FreeMonoid.toList w).drop i).length := by
      rw [List.length_drop]; omega
    have htake : ((FreeMonoid.toList w).drop i).take (k + 2) =
        ((FreeMonoid.toList w).drop i).take (k + 1) ++ [(FreeMonoid.toList w)[i + k + 1]] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp [List.getElem_drop, Nat.add_assoc]
    exact htake.symm

private theorem lift_ofList_map {α β : Type*} {N : Type*} [Monoid N]
    (f : β → N) (g : α → β) (l : List α) :
    FreeMonoid.lift f (FreeMonoid.ofList (l.map g)) =
      FreeMonoid.lift (f ∘ g) (FreeMonoid.ofList l) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : FreeMonoid.ofList ((a :: l).map g) =
        FreeMonoid.of (g a) * FreeMonoid.ofList (l.map g) := rfl
    have h2 : FreeMonoid.ofList (a :: l) = FreeMonoid.of a * FreeMonoid.ofList l := rfl
    rw [h1, h2, map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, ih]
    rfl

private theorem lift_finRange_eq_take {α : Type w} (w : FreeMonoid α) (L M : ℕ) :
    let c : Fin M → FreeMonoid α :=
      fun t ↦ FreeMonoid.ofList (((FreeMonoid.toList w).drop (t.val * L)).take L)
    FreeMonoid.lift c (FreeMonoid.ofList (List.finRange M)) =
      FreeMonoid.ofList ((FreeMonoid.toList w).take (M * L)) := by
  intro c
  induction M with
  | zero =>
    apply freeMonoid_ext_toList
    simp
  | succ M ih =>
    have hfin : List.finRange (M + 1) =
        (List.finRange M).map Fin.castSucc ++ [Fin.last M] :=
      List.finRange_succ_last
    have hsplit : FreeMonoid.ofList (List.finRange (M + 1)) =
        FreeMonoid.ofList ((List.finRange M).map Fin.castSucc) *
          FreeMonoid.of (Fin.last M) := by
      apply freeMonoid_ext_toList
      simp [hfin]
    rw [hsplit, map_mul, FreeMonoid.lift_eval_of, lift_ofList_map]
    have hc_comp : c ∘ Fin.castSucc =
        fun t : Fin M ↦ FreeMonoid.ofList (((FreeMonoid.toList w).drop (t.val * L)).take L) := by
      funext t; rfl
    rw [hc_comp, ih]
    apply freeMonoid_ext_toList
    simp only [FreeMonoid.toList_mul, c, Fin.val_last]
    rw [Nat.add_mul, one_mul, list_take_add]

private theorem finrank_range_mu_le_of_subword {α : Type w}
    (μ : FreeMonoid α →* Module.End K V) {x w : FreeMonoid α} (h : IsSubword x w) :
    Module.finrank K (LinearMap.range (μ w)) ≤ Module.finrank K (LinearMap.range (μ x)) := by
  rw [isSubword_iff] at h
  rcases h with ⟨u, v, rfl⟩
  rw [map_mul, map_mul]
  exact le_trans (finrank_range_mul_le_left _ _) (finrank_range_mul_le_right _ _)

private theorem finrank_range_mu_le_of_mem_toList {α : Type w}
    (μ : FreeMonoid α →* Module.End K V) {w : FreeMonoid α} {a : α}
    (ha : a ∈ FreeMonoid.toList w) :
    Module.finrank K (LinearMap.range (μ w)) ≤
      Module.finrank K (LinearMap.range (μ (FreeMonoid.of a))) := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ha
  have hsub : IsSubword (FreeMonoid.of a) w := by
    rw [isSubword_iff]
    refine ⟨FreeMonoid.ofList l₁, FreeMonoid.ofList l₂, ?_⟩
    apply freeMonoid_ext_toList
    simp [hl]
  exact finrank_range_mu_le_of_subword μ hsub

private theorem wordLength_lift_pos {α β : Type*} {f : α → FreeMonoid β}
    (hf : ∀ a, 0 < wordLength (f a)) {x : FreeMonoid α} (hx : x ≠ 1) :
    0 < wordLength (FreeMonoid.lift f x) := by
  have hne : FreeMonoid.toList x ≠ [] := fun h ↦ hx (wordLength_eq_zero_iff.mp (by
    rw [wordLength_eq, h]; rfl))
  rcases List.exists_cons_of_ne_nil hne with ⟨a, l, hl⟩
  have hx_eq : x = FreeMonoid.of a * FreeMonoid.ofList l := by
    apply freeMonoid_ext_toList
    simpa using hl
  rw [hx_eq, map_mul, FreeMonoid.lift_eval_of, wordLength_mul]
  exact Nat.add_pos_left (hf a) _

private theorem reutenauer_rank_bound :
    ∀ (r : ℕ) {α : Type w} (μ : FreeMonoid α →* Module.End K V) (w : FreeMonoid α),
      reutenauerBound (Module.finrank K V) r ≤ wordLength w →
      (∀ a ∈ FreeMonoid.toList w,
        Module.finrank K (LinearMap.range (μ (FreeMonoid.of a))) ≤ r) →
      ∃ x : FreeMonoid α, x ≠ 1 ∧ IsSubword x w ∧ IsPseudoregular (μ x) := by
  intro r
  induction r with
  | zero =>
    intro α μ w hlen hrank
    have hpos : 0 < (FreeMonoid.toList w).length := by
      have h1 : 1 ≤ (FreeMonoid.toList w).length := by
        simpa [reutenauerBound, wordLength_eq] using hlen
      omega
    let a := (FreeMonoid.toList w)[0]'hpos
    have ha_mem : a ∈ FreeMonoid.toList w := List.getElem_mem hpos
    have h0 : Module.finrank K (LinearMap.range (μ (FreeMonoid.of a))) = 0 :=
      Nat.eq_zero_of_le_zero (hrank a ha_mem)
    have hbot : LinearMap.range (μ (FreeMonoid.of a)) = ⊥ :=
      submodule_eq_bot_of_finrank_eq_zero h0
    have hzero : μ (FreeMonoid.of a) = 0 := by
      refine LinearMap.ext fun v ↦ ?_
      have hv : μ (FreeMonoid.of a) v ∈ (⊥ : Submodule K V) := by
        rw [← hbot]; exact ⟨v, rfl⟩
      simpa using hv
    refine ⟨FreeMonoid.of a, wordLength_pos_iff.mp (by simp), ?_, ?_⟩
    · have hsub := ofList_drop_take_isSubword w 0 1
      have htake : ((FreeMonoid.toList w).drop 0).take 1 = [a] := by
        simpa [a] using List.take_one_drop_eq_of_lt_length hpos
      rw [htake] at hsub
      exact hsub
    · rw [hzero]
      exact isPseudoregular_zero
  | succ r ih =>
    intro α μ w hlen hrank
    set d := Module.finrank K V with hd
    set L := d.choose (r + 1) + 2
    set M := reutenauerBound d r
    have hLM : L * M ≤ (FreeMonoid.toList w).length := by
      simpa [reutenauerBound, wordLength_eq, L, M] using hlen
    let c : Fin M → FreeMonoid α :=
      fun t ↦ FreeMonoid.ofList (((FreeMonoid.toList w).drop (t.val * L)).take L)
    have hc_len : ∀ t : Fin M, wordLength (c t) = L := by
      intro t
      have hbound : t.val * L + L ≤ (FreeMonoid.toList w).length := by
        have h1 : (t.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L t.isLt
        have h2 : M * L = L * M := Nat.mul_comm M L
        rw [Nat.add_mul, one_mul] at h1
        omega
      simp only [c, wordLength_ofList, List.length_take, List.length_drop]
      omega
    have hc_sub : ∀ t : Fin M, IsSubword (c t) w :=
      fun t ↦ ofList_drop_take_isSubword w (t.val * L) L
    by_cases hex : ∃ (t : Fin M) (x : FreeMonoid α),
        x ≠ 1 ∧ IsSubword x (c t) ∧ IsPseudoregular (μ x)
    · rcases hex with ⟨t, x, hx1, hxsub, hxp⟩
      exact ⟨x, hx1, hxsub.trans (hc_sub t), hxp⟩
    · push Not at hex
      have hc_rank : ∀ t : Fin M, Module.finrank K (LinearMap.range (μ (c t))) ≤ r := by
        intro t
        by_contra hgt
        have hge : r + 1 ≤ Module.finrank K (LinearMap.range (μ (c t))) := by omega
        have hct_len : L ≤ (FreeMonoid.toList (c t)).length := by
          have := hc_len t
          rw [wordLength_eq] at this
          omega
        let B : Fin L → Module.End K V :=
          fun j ↦ μ (FreeMonoid.of ((FreeMonoid.toList (c t))[j.val]'(by omega)))
        have hB_rank : ∀ (i k : ℕ) (h : i + k < L),
            Module.finrank K (LinearMap.range (blockProd B i k h)) = r + 1 := by
          intro i k h
          rw [blockProd_eq_mu_slice μ (c t) (hc_len t).ge i k h]
          let y := FreeMonoid.ofList (((FreeMonoid.toList (c t)).drop i).take (k + 1))
          have hy_sub : IsSubword y (c t) := ofList_drop_take_isSubword (c t) i (k + 1)
          have hlower : r + 1 ≤ Module.finrank K (LinearMap.range (μ y)) :=
            le_trans hge (finrank_range_mu_le_of_subword μ hy_sub)
          have hy_len : 0 < (FreeMonoid.toList y).length := by
            simp only [y, List.length_take, List.length_drop]
            omega
          let a := (FreeMonoid.toList y)[0]'hy_len
          have ha_y : a ∈ FreeMonoid.toList y := List.getElem_mem hy_len
          have ha_w : a ∈ FreeMonoid.toList w := by
            have hy_w : IsSubword y w := hy_sub.trans (hc_sub t)
            rw [isSubword_iff] at hy_w
            rcases hy_w with ⟨u, v, huv⟩
            rw [huv, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
            exact List.mem_append_left _ (List.mem_append_right _ ha_y)
          have hupper : Module.finrank K (LinearMap.range (μ y)) ≤ r + 1 :=
            le_trans (finrank_range_mu_le_of_mem_toList μ ha_y) (hrank a ha_w)
          exact le_antisymm hupper hlower
        have hB_not : ∀ (i k : ℕ) (h : i + k < L), ¬ IsPseudoregular (blockProd B i k h) := by
          intro i k h
          rw [blockProd_eq_mu_slice μ (c t) (hc_len t).ge i k h]
          let y := FreeMonoid.ofList (((FreeMonoid.toList (c t)).drop i).take (k + 1))
          have hy_ne : y ≠ 1 := by
            apply wordLength_pos_iff.mp
            simp only [y, wordLength_ofList, List.length_take, List.length_drop]
            omega
          exact hex t y hy_ne (ofList_drop_take_isSubword (c t) i (k + 1))
        exact single_rank_contradiction hd.symm B hB_rank hB_not
      let μ' : FreeMonoid (ULift.{w} (Fin M)) →* Module.End K V :=
        FreeMonoid.lift fun t ↦ μ (c t.down)
      let Φ : FreeMonoid (ULift.{w} (Fin M)) →* FreeMonoid α :=
        FreeMonoid.lift fun t ↦ c t.down
      let w' : FreeMonoid (ULift.{w} (Fin M)) :=
        FreeMonoid.ofList ((List.finRange M).map ULift.up)
      have hw'_len : M ≤ wordLength w' := by
        simp [w']
      have hw'_rank : ∀ t ∈ FreeMonoid.toList w',
          Module.finrank K (LinearMap.range (μ' (FreeMonoid.of t))) ≤ r := by
        intro t _
        simp only [μ', FreeMonoid.lift_eval_of]
        exact hc_rank t.down
      obtain ⟨x', hx'1, hx'sub, hx'p⟩ := ih μ' w' hw'_len hw'_rank
      have hμΦ : ∀ z : FreeMonoid (ULift.{w} (Fin M)), μ (Φ z) = μ' z := by
        have hhom : μ.comp Φ = μ' := by
          apply FreeMonoid.hom_eq
          intro t
          simp [μ', Φ]
        intro z
        exact DFunLike.congr_fun hhom z
      have hΦw' : Φ w' = FreeMonoid.ofList ((FreeMonoid.toList w).take (M * L)) := by
        dsimp only [Φ, w']
        rw [lift_ofList_map]
        exact lift_finRange_eq_take w L M
      have hΦw'_sub : IsSubword (Φ w') w := by
        rw [hΦw']
        simpa using ofList_drop_take_isSubword w 0 (M * L)
      refine ⟨Φ x', ?_, (map_isSubword Φ hx'sub).trans hΦw'_sub, ?_⟩
      · exact wordLength_pos_iff.mp (wordLength_lift_pos (fun t ↦ by
          rw [hc_len t.down]; omega) hx'1)
      · rw [hμΦ x']
        exact hx'p

end ExteriorPowerHelpers

/-- Theorem 5.8 (after Reutenauer [REUT80, Theorem 3]): Let `V` be a finite-dimensional vector
space over a field `K`. Then there exists `N ∈ ℕ` (depending only on `dim V`) such that for every
(not necessarily finite) alphabet `α`, every monoid homomorphism `μ : α* → End(V)`, and every word
`w ∈ α*` with `|w| ≥ N`, there exists a nonempty subword `x` of `w` such that `μ(x)` is
pseudoregular. -/
theorem reutenauer_exists_subword_isPseudoregular {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] :
    ∃ N : ℕ, ∀ {α : Type w} (μ : FreeMonoid α →* Module.End K V) (w : FreeMonoid α),
      N ≤ wordLength w → ∃ x : FreeMonoid α, x ≠ 1 ∧ IsSubword x w ∧ IsPseudoregular (μ x) := by
  refine ⟨reutenauerBound (Module.finrank K V) (Module.finrank K V), fun μ w hlen ↦ ?_⟩
  exact reutenauer_rank_bound (Module.finrank K V) μ w hlen fun _ _ ↦ Submodule.finrank_le _

end Papers.arxiv_2309_02758

end
