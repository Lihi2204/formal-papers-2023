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
public import Papers.arxiv_2309_02758.Semimodules

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Pseudoregular Endomorphisms

Formalizes Section 4 of Andreas Maletti and Nils Oskar Nuernbergk, *Pumping Lemmata for
Recognizable Weighted Languages over Artinian Semirings* (`arXiv:2309.02758`).

## Main definitions

- `restrictRangeEnd`: the induced endomorphism `α_* : im α → im α` defined by `α_*(u) = α(u)`.

## Main results

- `isPseudoregular_iff_exists_factor`: Lemma 4.1 (`pseudocharacterization`), characterizing
  pseudoregularity via `α = γβ` with `im β = im (βγβ)`.
- `isPseudoregular_iff_bijective_restrictRange`, `isPseudoregular_iff_range_inf_ker_eq_bot`:
  Lemma 4.3, characterizing pseudoregularity over Artinian semirings via bijectivity of `α_*`
  and over rings via `im α ∩ ker α = {0}`.
- `pseudoregular_seq_nonvanishing_window`, `pseudoregular_seq_infinite`: Theorem 4.4 (`sequence`),
  showing that for pseudoregular `α` on `M` with finite-length dual `M∨`, `f(α(v)) ≠ 0` implies
  `f(α^k(v)) ≠ 0` for infinitely many `k` with at most `ℓ(M∨)` consecutive zeros.
- `isPseudoregular_pow_semimoduleLength`: Lemma 4.5 (`pseudopower`), showing `α ^ ℓ(M)` is
  pseudoregular for any endomorphism `α` of a finite-length semimodule `M`.
-/

public section

namespace Papers.arxiv_2309_02758

universe u v

/-! ### Lemma 4.1 (`pseudocharacterization`) and Lemma 4.3 -/

section Characterizations

variable {S : Type u} {M : Type v} [Semiring S] [AddCommMonoid M] [Module S M]

/-- The induced endomorphism `α_* : im α → im α` defined by `α_*(u) = α(u)` (Section 4). -/
def restrictRangeEnd (α : Module.End S M) : Module.End S (LinearMap.range α) where
  toFun u := ⟨α u.1, ⟨u.1, rfl⟩⟩
  map_add' u v := Subtype.ext (map_add α u.1 v.1)
  map_smul' r u := Subtype.ext (map_smul α r u.1)

@[simp] theorem restrictRangeEnd_apply_coe (α : Module.End S M) (u : LinearMap.range α) :
    (restrictRangeEnd α u).1 = α u.1 := by
  rfl

private theorem range_mul_eq_map (g f : Module.End S M) :
    LinearMap.range (g * f) = Submodule.map g (LinearMap.range f) :=
  LinearMap.range_comp f g

/-- Lemma 4.1 (`pseudocharacterization`, after Reutenauer [REUT80, Prop. 1]):
`α ∈ End(M)` is pseudoregular (`im α = im (α ^ 2)`) iff there exist `γ, β ∈ End(M)` with
`α = γ * β` and `im β = im (β * γ * β)`. -/
theorem isPseudoregular_iff_exists_factor (α : Module.End S M) :
    IsPseudoregular α ↔
      ∃ γ β : Module.End S M, α = γ * β ∧ LinearMap.range β = LinearMap.range (β * γ * β) := by
  rw [isPseudoregular_iff]
  constructor
  · intro h
    refine ⟨1, α, by simp, ?_⟩
    simpa [sq] using h
  · rintro ⟨γ, β, rfl, hβ⟩
    have h1 : LinearMap.range ((γ * β) ^ 2) = Submodule.map γ (LinearMap.range (β * γ * β)) := by
      rw [sq, mul_assoc, ← mul_assoc β γ β, range_mul_eq_map]
    have h2 : LinearMap.range (γ * β) = Submodule.map γ (LinearMap.range β) :=
      range_mul_eq_map γ β
    rw [h1, ← hβ, ← h2]

/-- An endomorphism `α` is pseudoregular iff `α_* : im α → im α` is surjective. -/
theorem isPseudoregular_iff_surjective_restrictRange (α : Module.End S M) :
    IsPseudoregular α ↔ Function.Surjective (restrictRangeEnd α) := by
  rw [isPseudoregular_iff]
  constructor
  · intro h ⟨y, hy⟩
    have hy2 : y ∈ LinearMap.range (α ^ 2) := by rwa [← h]
    rcases hy2 with ⟨x, rfl⟩
    refine ⟨⟨α x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
    change α (α x) = (α ^ 2) x
    rw [sq, mul_apply_eq_comp]
  · intro hsurj
    apply le_antisymm
    · rintro y hy
      obtain ⟨⟨z, ⟨x, rfl⟩⟩, hz⟩ := hsurj ⟨y, hy⟩
      refine ⟨x, ?_⟩
      rw [sq, mul_apply_eq_comp]
      exact congrArg Subtype.val hz
    · rintro y ⟨x, rfl⟩
      rw [sq, mul_apply_eq_comp]
      exact ⟨α x, rfl⟩

/-- Lemma 4.3 (first part): Over an Artinian semiring `S`, an endomorphism `α` of a finite-length
semimodule `M` is pseudoregular iff `α_* : im α → im α` is bijective (a linear isomorphism). -/
theorem isPseudoregular_iff_bijective_restrictRange {R : Type u} [CommSemiring R]
    {N : Type v} [AddCommMonoid N] [Module R N]
    (hR : IsArtinianSemiring R) (hN : HasFiniteLength R N) (α : Module.End R N) :
    IsPseudoregular α ↔ Function.Bijective (restrictRangeEnd α) := by
  rw [isPseudoregular_iff_surjective_restrictRange]
  have hIm : HasFiniteLength R (LinearMap.range α) := hN.range α
  constructor
  · intro hsurj
    exact ⟨injective_of_surjective_of_isArtinianSemiring hR hIm hsurj, hsurj⟩
  · exact Function.Bijective.surjective

/-- Lemma 4.3 (ring specialization): Over a commutative ring `R`, an endomorphism `α` of a
finite-length module `N` is pseudoregular iff `im α ∩ ker α = ⊥`. -/
theorem isPseudoregular_iff_range_inf_ker_eq_bot {R : Type u} [CommRing R]
    {N : Type v} [AddCommGroup N] [Module R N]
    (hN : HasFiniteLength R N) (α : Module.End R N) :
    IsPseudoregular α ↔ LinearMap.range α ⊓ LinearMap.ker α = ⊥ := by
  have hIm : HasFiniteLength R (LinearMap.range α) := hN.range α
  have hker_iff : Function.Injective (restrictRangeEnd α) ↔
      LinearMap.range α ⊓ LinearMap.ker α = ⊥ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff, eq_bot_iff]
    constructor
    · intro h x ⟨hxR, hxK⟩
      have hmem : (⟨x, hxR⟩ : LinearMap.range α) ∈ LinearMap.ker (restrictRangeEnd α) := by
        rw [LinearMap.mem_ker]
        exact Subtype.ext hxK
      have h0 := h hmem
      rw [Submodule.mem_bot] at h0 ⊢
      exact congrArg Subtype.val h0
    · intro h ⟨x, hxR⟩ hx
      rw [LinearMap.mem_ker] at hx
      have hxK : x ∈ LinearMap.ker α := congrArg Subtype.val hx
      have h0 : x ∈ (⊥ : Submodule R N) := h ⟨hxR, hxK⟩
      rw [Submodule.mem_bot] at h0 ⊢
      exact Subtype.ext h0
  rw [← hker_iff, isPseudoregular_iff_surjective_restrictRange]
  constructor
  · intro hsurj
    have hexact : Function.Exact (LinearMap.ker (restrictRangeEnd α)).subtype
        (restrictRangeEnd α) := by
      rw [LinearMap.exact_iff, Submodule.range_subtype]
    have hlen := Module.length_eq_add_of_exact (LinearMap.ker (restrictRangeEnd α)).subtype
      (restrictRangeEnd α) (Submodule.injective_subtype _) hsurj hexact
    have hfin : Module.length R (LinearMap.range α) ≠ ⊤ := by
      rw [← semimoduleLength_eq_moduleLength]
      exact hIm.ne_top
    have hker0 : Module.length R (LinearMap.ker (restrictRangeEnd α)) = 0 := by
      have h1 : Module.length R (LinearMap.range α) =
          0 + Module.length R (LinearMap.range α) := by simp
      exact WithTop.add_right_cancel hfin (hlen.symm.trans h1)
    rw [Module.length_eq_zero_iff] at hker0
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker (restrictRangeEnd α)) 0)
  · exact surjective_of_injective_of_hasFiniteLength hIm

end Characterizations

/-! ### Theorem 4.4 (`sequence`): Non-vanishing of `f(α^k(v))` -/

section Sequence

variable {S : Type u} {M : Type v} [CommSemiring S] [AddCommMonoid M] [Module S M]

/-- Restriction linear map `ρ : M∨ → (im α)∨` sending `g ↦ g|_{im α}` (Theorem 4.4). -/
private def dualRestrictRange (α : Module.End S M) :
    Module.Dual S M →ₗ[S] Module.Dual S (LinearMap.range α) where
  toFun g := g.comp (LinearMap.range α).subtype
  map_add' g₁ g₂ := by ext u; rfl
  map_smul' r g := by ext u; rfl

/-- Step (i)–(ii) of Theorem 4.4 (`sequence`): if `M∨` has finite length, `α` is pseudoregular,
and `r = ℓ(im ρ) + 1`, then for every `n₀ : ℕ` there are scalars `μ : Fin r → S` expressing
`f ∘ α^(n₀ + 1)` on `im α` in terms of `f ∘ α^(n₀ + 1 + j)` for `1 ≤ j ≤ r`. -/
private theorem exists_linear_relation_of_pseudoregular
    (hDual : HasFiniteLength S (Module.Dual S M))
    {α : Module.End S M} (hα : IsPseudoregular α) (f : Module.Dual S M) (n₀ : ℕ) :
    ∃ (r : ℕ) (μ : Fin r → S),
      r = (semimoduleLength S (LinearMap.range (dualRestrictRange α))).toNat + 1 ∧
      ∀ v : M, f ((α ^ (n₀ + 1)) v) =
        ∑ j : Fin r, μ j * f ((α ^ (n₀ + (j.val + 1) + 1)) v) := by
  classical
  let ρ := dualRestrictRange α
  have hIm : HasFiniteLength S (LinearMap.range ρ) := hDual.range ρ
  have hsurj : Function.Surjective (restrictRangeEnd α) :=
    (isPseudoregular_iff_surjective_restrictRange α).mp hα
  let αStar : LinearMap.range α → LinearMap.range α := Function.surjInv hsurj
  have hαStar : ∀ u : LinearMap.range α, α (αStar u).1 = u.1 := fun u ↦
    congrArg Subtype.val (Function.surjInv_eq hsurj u)
  let fSeq : ℕ → LinearMap.range ρ :=
    fun i ↦ ⟨ρ (f.comp (α ^ (n₀ + i))), ⟨f.comp (α ^ (n₀ + i)), rfl⟩⟩
  have hfSeq_apply : ∀ (i : ℕ) (u : LinearMap.range α),
      (fSeq i).1 u = f ((α ^ (n₀ + i)) u.1) := fun _ _ ↦ rfl
  have hfSeq_step : ∀ (i : ℕ) (u : LinearMap.range α),
      (fSeq (i + 1)).1 (αStar u) = (fSeq i).1 u := by
    intro i u
    rw [hfSeq_apply, hfSeq_apply, ← Nat.add_assoc, pow_succ, mul_apply_eq_comp, hαStar u]
  let L := (semimoduleLength S (LinearMap.range ρ)).toNat
  let r := L + 1
  let Msub : ℕ → Submodule S (LinearMap.range ρ) :=
    fun i ↦ Submodule.span S (Set.range (fun j : Fin (i + 1) ↦ fSeq (r - j.val)))
  have hmono_nat : Monotone Msub := by
    refine monotone_nat_of_le_succ fun i ↦ Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨j.castSucc, rfl⟩
  have hmono : Monotone (fun i : Fin (r + 1) ↦ Msub i.val) :=
    fun _ _ h ↦ hmono_nat h
  obtain ⟨i₀, hi₀⟩ := hIm.exists_eq_succ_of_mono (fun i : Fin (r + 1) ↦ Msub i.val) hmono
  have hstab : ∀ k : ℕ, k + 1 < r → Msub k = Msub (k + 1) → Msub (k + 1) = Msub (k + 2) := by
    intro k hklt hkEq
    apply le_antisymm
    · exact hmono_nat (Nat.le_succ _)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.val ≤ k + 1
      · exact Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩
      · have hjEq : j.val = k + 2 := by omega
        have hmem_k1 : fSeq (r - (k + 1)) ∈ Msub (k + 1) :=
          Submodule.subset_span ⟨⟨k + 1, by omega⟩, rfl⟩
        rw [← hkEq] at hmem_k1
        let g : Fin (k + 1) → LinearMap.range ρ := fun t ↦ fSeq (r - t.val)
        have hspan : Submodule.span S (Set.range g) =
            LinearMap.range (Fintype.linearCombination S g) := by
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨t, rfl⟩
            exact ⟨Pi.single t 1, by simp [Fintype.linearCombination_apply_single]⟩
          · rintro _ ⟨c, rfl⟩
            rw [Fintype.linearCombination_apply]
            exact Submodule.sum_mem _ fun t _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
        have hmem_rng : fSeq (r - (k + 1)) ∈ LinearMap.range (Fintype.linearCombination S g) := by
          rwa [← hspan]
        rcases hmem_rng with ⟨c, hc⟩
        rw [Fintype.linearCombination_apply] at hc
        have hrel : fSeq (r - (k + 2)) =
            ∑ t : Fin (k + 1), c t • fSeq (r - (t.val + 1)) := by
          apply Subtype.ext
          apply LinearMap.ext
          intro u
          have hstep1 : (fSeq (r - (k + 2))).1 u = (fSeq (r - (k + 1))).1 (αStar u) := by
            have hidx : r - (k + 2) + 1 = r - (k + 1) := by omega
            rw [← hidx, hfSeq_step]
          rw [hstep1, ← hc]
          have hsum_val : (∑ t : Fin (k + 1), c t • g t).1 (αStar u) =
              ∑ t : Fin (k + 1), c t * (g t).1 (αStar u) := by
            simp [LinearMap.sum_apply, smul_eq_mul]
          have hsum_rhs : (∑ t : Fin (k + 1), c t • fSeq (r - (t.val + 1))).1 u =
              ∑ t : Fin (k + 1), c t * (fSeq (r - (t.val + 1))).1 u := by
            simp [LinearMap.sum_apply, smul_eq_mul]
          rw [hsum_val, hsum_rhs]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hidx_t : r - (t.val + 1) + 1 = r - t.val := by omega
          congr 1
          change (fSeq (r - t.val)).1 (αStar u) = (fSeq (r - (t.val + 1))).1 u
          rw [← hidx_t, hfSeq_step]
        dsimp only
        rw [hjEq, hrel]
        exact Submodule.sum_mem _ fun t _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t.val + 1, by omega⟩, rfl⟩)
  have hfinal : ∀ m : ℕ, m < r → i₀.val ≤ m → Msub m = Msub (m + 1) := by
    intro m hm him
    induction m with
    | zero =>
      have h0 : i₀.val = 0 := by omega
      simpa only [Fin.val_castSucc, Fin.val_succ, h0] using hi₀
    | succ m ih =>
      by_cases hEq : i₀.val = m + 1
      · simpa only [Fin.val_castSucc, Fin.val_succ, hEq] using hi₀
      · exact hstab m hm (ih (by omega) (by omega))
  have htop_eq : Msub (r - 1) = Msub r := by
    have h1 := hfinal (r - 1) (by omega) (by omega)
    have h2 : r - 1 + 1 = r := by omega
    rwa [h2] at h1
  have hf0_mem : fSeq 0 ∈ Msub (r - 1) := by
    rw [htop_eq]
    exact Submodule.subset_span ⟨⟨r, Nat.lt_succ_self r⟩, by simp⟩
  let g0 : Fin r → LinearMap.range ρ := fun j ↦ fSeq (r - j.val)
  have hspan0 : Submodule.span S (Set.range g0) =
      LinearMap.range (Fintype.linearCombination S g0) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by simp [Fintype.linearCombination_apply_single]⟩
    · rintro _ ⟨c, rfl⟩
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hMsub_eq : Msub (r - 1) = Submodule.span S (Set.range g0) := rfl
  rw [hMsub_eq, hspan0] at hf0_mem
  rcases hf0_mem with ⟨c, hc⟩
  rw [Fintype.linearCombination_apply] at hc
  refine ⟨r, fun j ↦ c ⟨r - 1 - j.val, by omega⟩, rfl, fun v ↦ ?_⟩
  let u : LinearMap.range α := ⟨α v, ⟨v, rfl⟩⟩
  have heval : (fSeq 0).1 u = (∑ j : Fin r, c j • g0 j).1 u := by rw [hc]
  have hlhs : (fSeq 0).1 u = f ((α ^ (n₀ + 1)) v) := by
    rw [hfSeq_apply]
    change f ((α ^ (n₀ + 0)) (α v)) = f ((α ^ (n₀ + 1)) v)
    rw [Nat.add_zero, pow_succ, mul_apply_eq_comp]
  have hrhs : (∑ j : Fin r, c j • g0 j).1 u =
      ∑ j : Fin r, c j * f ((α ^ (n₀ + (r - j.val) + 1)) v) := by
    simp only [Submodule.coe_sum, LinearMap.sum_apply, SetLike.val_smul,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
  rw [← hlhs, heval, hrhs]
  let revEquiv : Fin r ≃ Fin r :=
    { toFun := fun j ↦ ⟨r - 1 - j.val, by omega⟩
      invFun := fun j ↦ ⟨r - 1 - j.val, by omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp revEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hidx : r - (r - 1 - j.val) = j.val + 1 := by omega
  simp [revEquiv, hidx]

/-- Theorem 4.4 (`sequence`, precise window bound): If `M∨` has finite length, `α ∈ End(M)` is
pseudoregular, `f ∈ M∨`, `v ∈ M`, and `f(α(v)) ≠ 0`, then at most `ℓ(M∨)` consecutive terms of
`k ↦ f(α^k(v))` vanish in a row: every window `[k, k + ℓ(M∨)]` contains a nonzero term. -/
theorem pseudoregular_seq_nonvanishing_window
    (hDual : HasFiniteLength S (Module.Dual S M))
    {α : Module.End S M} (hα : IsPseudoregular α)
    (f : Module.Dual S M) (v : M) (h1 : f (α v) ≠ 0) (k : ℕ) :
    ∃ j ≤ (semimoduleLength S (Module.Dual S M)).toNat, f ((α ^ (k + j)) v) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  have hL_pos : 1 ≤ (semimoduleLength S (Module.Dual S M)).toNat := by
    have hnt : Nontrivial (Module.Dual S M) :=
      ⟨⟨f, 0, fun hf0 ↦ h1 (by simp [hf0])⟩⟩
    have hpos : 0 < semimoduleLength S (Module.Dual S M) := semimoduleLength_pos_iff.mpr hnt
    rw [← hDual.natCast_toNat] at hpos
    exact Nat.cast_pos.mp hpos
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · exact h1 (by simpa using hall 1 hL_pos)
    · exact h1 (by simpa using hall 0 (Nat.zero_le _))
  let posSet : Finset ℕ := (Finset.range k).filter fun m ↦ 1 ≤ m ∧ f ((α ^ m) v) ≠ 0
  have h1_mem : 1 ∈ posSet := by
    simp only [posSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, le_rfl, by simpa using h1⟩
  have hne : posSet.Nonempty := ⟨1, h1_mem⟩
  let n := posSet.max' hne
  have hn_mem : n ∈ posSet := Finset.max'_mem posSet hne
  simp only [posSet, Finset.mem_filter, Finset.mem_range] at hn_mem
  rcases hn_mem with ⟨hn_lt, hn_ge1, hn_ne⟩
  have hzero_after : ∀ m, n < m → m ≤ k + (semimoduleLength S (Module.Dual S M)).toNat →
      f ((α ^ m) v) = 0 := by
    intro m hnm hmle
    by_cases hmk : m < k
    · by_contra hm_ne
      have hm_mem : m ∈ posSet := by
        simp only [posSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨hmk, by omega, hm_ne⟩
      have hle_n : m ≤ n := Finset.le_max' posSet m hm_mem
      omega
    · have hj : m - k ≤ (semimoduleLength S (Module.Dual S M)).toNat := by omega
      have hkj : k + (m - k) = m := by omega
      rw [← hkj]
      exact hall (m - k) hj
  obtain ⟨r, μ, hr_eq, hrel⟩ :=
    exists_linear_relation_of_pseudoregular hDual hα f (n - 1)
  have hr_le : r ≤ (semimoduleLength S (Module.Dual S M)).toNat + 1 := by
    rw [hr_eq]
    have hle := semimoduleLength_range_le (dualRestrictRange α)
    rw [← (hDual.range (dualRestrictRange α)).natCast_toNat, ← hDual.natCast_toNat] at hle
    exact Nat.add_le_add_right (Nat.cast_le.mp hle) 1
  have hn_eq : n - 1 + 1 = n := by omega
  have hfn := hrel v
  rw [hn_eq] at hfn
  have hsum_zero : ∑ j : Fin r, μ j * f ((α ^ (n - 1 + (j.val + 1) + 1)) v) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hidx_gt : n < n - 1 + (j.val + 1) + 1 := by omega
    have hidx_le : n - 1 + (j.val + 1) + 1 ≤
        k + (semimoduleLength S (Module.Dual S M)).toNat := by omega
    rw [hzero_after _ hidx_gt hidx_le, mul_zero]
  rw [hsum_zero] at hfn
  exact hn_ne hfn

/-- Theorem 4.4 (`sequence`, after Jacob [JAC80, Thm. 2.2]): If `M∨` has finite length,
`α ∈ End(M)` is pseudoregular, `f ∈ M∨`, `v ∈ M`, and `f(α(v)) ≠ 0`, then `f(α^k(v)) ≠ 0` for
infinitely many `k ∈ ℕ`. -/
theorem pseudoregular_seq_infinite
    (hDual : HasFiniteLength S (Module.Dual S M))
    {α : Module.End S M} (hα : IsPseudoregular α)
    (f : Module.Dual S M) (v : M) (h1 : f (α v) ≠ 0) :
    {k : ℕ | f ((α ^ k) v) ≠ 0}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  obtain ⟨j, _, hj⟩ := pseudoregular_seq_nonvanishing_window hDual hα f v h1 (N + 1)
  exact ⟨N + 1 + j, hj, by omega⟩

end Sequence

/-! ### Lemma 4.5 (`pseudopower`): `α ^ ℓ(M)` is pseudoregular -/

section Pseudopower

/-- Lemma 4.5 (`pseudopower`, after Jacob [JAC80, Prop. 2.1]): For any finite-length semimodule
`M` and `α ∈ End(M)`, the power `α ^ ℓ(M)` is pseudoregular. -/
theorem isPseudoregular_pow_semimoduleLength {S : Type u} {M : Type v}
    [Semiring S] [AddCommMonoid M] [Module S M]
    (hM : HasFiniteLength S M) (α : Module.End S M) :
    IsPseudoregular (α ^ (semimoduleLength S M).toNat) := by
  let n := (semimoduleLength S M).toNat
  let c : Fin (n + 2) → Submodule S M :=
    fun i ↦ if i.val ≤ n then LinearMap.range (α ^ i.val) else ⊥
  have hrange_anti : ∀ k : ℕ, LinearMap.range (α ^ (k + 1)) ≤ LinearMap.range (α ^ k) := by
    intro k y hy
    rcases hy with ⟨x, rfl⟩
    rw [pow_succ, mul_apply_eq_comp]
    exact ⟨α x, rfl⟩
  have hc : Antitone c := by
    refine Fin.antitone_iff_succ_le.mpr fun i ↦ ?_
    by_cases hi : i.val + 1 ≤ n
    · have hi0 : i.val ≤ n := by omega
      simp only [c, Fin.val_succ, Fin.val_castSucc, hi, hi0, ↓reduceIte]
      exact hrange_anti i.val
    · simp only [c, Fin.val_succ, hi, ↓reduceIte]
      exact bot_le
  obtain ⟨i, hi⟩ := hM.exists_eq_succ_of_anti c hc
  rw [isPseudoregular_iff]
  by_cases hin : i.val = n
  · have hbot : LinearMap.range (α ^ n) = ⊥ := by
      have hi0 : i.castSucc.val ≤ n := by simp [hin]
      have hi1 : ¬ (i.succ.val ≤ n) := by simp [hin]
      have h' : (if i.castSucc.val ≤ n then LinearMap.range (α ^ i.castSucc.val) else ⊥) =
          (if i.succ.val ≤ n then LinearMap.range (α ^ i.succ.val) else ⊥) := hi
      simp only [hi0, hi1, ↓reduceIte] at h'
      simpa [hin] using h'
    apply le_antisymm
    · rw [hbot]; exact bot_le
    · rintro y ⟨x, rfl⟩
      rw [sq, mul_apply_eq_comp]
      exact ⟨(α ^ n) x, rfl⟩
  · have hi0 : i.castSucc.val ≤ n := by simp only [Fin.val_castSucc]; omega
    have hi1 : i.succ.val ≤ n := by simp only [Fin.val_succ]; omega
    have hstep : LinearMap.range (α ^ i.val) = LinearMap.range (α ^ (i.val + 1)) := by
      have h' : (if i.castSucc.val ≤ n then LinearMap.range (α ^ i.castSucc.val) else ⊥) =
          (if i.succ.val ≤ n then LinearMap.range (α ^ i.succ.val) else ⊥) := hi
      simp only [hi0, hi1, ↓reduceIte] at h'
      simpa only [Fin.val_castSucc, Fin.val_succ] using h'
    have hconst : ∀ t : ℕ, LinearMap.range (α ^ (i.val + t)) = LinearMap.range (α ^ i.val) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 : LinearMap.range (α ^ (i.val + (t + 1))) =
            Submodule.map α (LinearMap.range (α ^ (i.val + t))) := by
          rw [← Nat.add_assoc, pow_succ', range_mul_eq_map]
        rw [h1, ih, ← range_mul_eq_map, ← pow_succ', ← hstep]
    have h1 : LinearMap.range (α ^ n) = LinearMap.range (α ^ i.val) := by
      have : i.val + (n - i.val) = n := by omega
      rw [← this, hconst]
    have h2 : LinearMap.range ((α ^ n) ^ 2) = LinearMap.range (α ^ i.val) := by
      rw [← pow_mul]
      have : i.val + (n * 2 - i.val) = n * 2 := by omega
      rw [← this, hconst]
    rw [h1, h2]

end Pseudopower

end Papers.arxiv_2309_02758

end
