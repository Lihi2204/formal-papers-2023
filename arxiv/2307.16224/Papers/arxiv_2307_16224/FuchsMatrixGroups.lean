module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev, "On
   Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups", arXiv:2307.16224v1,
   https://arxiv.org/abs/2307.16224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16224.PadicTranscendence

import Papers.arxiv_2307_16224.Defs

/-!
# Fuchs $p$-Adic Matrix Groups and Endomorphism Rigidity

This module constructs the Fuchs–Corner $p$-adic matrix torsion-free abelian groups
`FuchsMatrixGroup p r s π` inside $\mathbb{Q}^{r + s}$ (Fuchs, *Abelian Groups*, §88,
Example 5 and Exercise 6) and their scalar localizations `ratScaleSubgroup R`, establishing:

1. **Exact $p$-adic characterization (`mem_fuchsMatrixGroup_iff`)**: an element
   $x \in \mathbb{Q}^{r + s}$ lies in `FuchsMatrixGroup p r s π` iff all coordinates lie in
   $\mathbb{Z}[1/p]$ and $x_{r+j} - \sum_i x_i \pi_{ij} \in \mathbb{Z}_p$ for every $j$.
2. **Rank, containment, and homogeneity**: `FuchsMatrixGroup p r s π` contains $\mathbb{Z}^{r+s}$,
   lies in $\mathbb{Z}[1/p]^{r+s}$, has rational rank $r + s$, and is homogeneous of zero type
   when $s \ge 1$ and $\pi$ is algebraically independent over $\mathbb{Q}$.
3. **Scalar localization `ratScaleSubgroup R`**: for $1 \in R \le \mathbb{Z}[\{q \ne p\}^{-1}]$,
   `ratScaleSubgroup R (FuchsMatrixGroup p r s π)` is isomorphic to
   $R \otimes_{\mathbb{Z}} \mathrm{FuchsMatrixGroup}$, has rational rank $r + s$, and is
   homogeneous of type $[\chi_R(1)]$.
4. **Homomorphism vanishing and endomorphism rigidity**: disjoint algebraically independent
   blocks have $\mathrm{Hom} = 0$, and for $r = 1, s \ge 1$ every endomorphism of
   `FuchsMatrixGroup p 1 s π` is integer scalar multiplication.

## Main declarations

- `stdBasis`, `fuchsApprox`, `FuchsMatrixGroup`, `mem_fuchsMatrixGroup_iff`: construction and
  $p$-adic membership criterion.
- `ratRank_fuchsMatrixGroup`, `isHomogeneous_fuchsMatrixGroup`: rational rank and homogeneity.
- `ratScaleSubgroup`, `ratScaleEquivTensor`, `ratRank_ratScale_fuchsMatrixGroup`,
  `isHomogeneous_ratScale_fuchsMatrixGroup`: localized groups $R \otimes_{\mathbb{Z}} G$.
- `hom_eq_zero_of_algebraicIndependent_ratScale`, `hom_eq_zero_of_algebraicIndependent`,
  `end_eq_zsmul_fuchsMatrixGroup`: homomorphism vanishing and $\mathrm{End}(G) = \mathbb{Z}$.

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Subsection 2.1 (`main.tex:397-401`, `main.tex:449-483`, `main.tex:595-609`, Fuchs §88 matrix
    constructions and tensor products $G \otimes R$ used in `FuchsExamples.lean` and
    `FuchsNonPureAndRanks.lean`).

## Formalization Notes

None (see `FuchsNonPureAndRanks.lean` and `README.md#formalization-notes` for the Subsection 2.1
examples built on these groups).
-/

open scoped TensorProduct

public section

namespace Papers.arxiv_2307_16224

section Helpers

private lemma fin_castAdd_ne_natAdd {r s : ℕ} (i : Fin r) (j : Fin s) :
    Fin.castAdd s i ≠ Fin.natAdd r j :=
  Fin.ne_of_lt (show (Fin.castAdd s i : ℕ) < (Fin.natAdd r j : ℕ) from
    lt_of_lt_of_le i.isLt (Nat.le_add_right r j.1))

private lemma padic_norm_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (I : Finset ι)
    (f : ι → ℚ_[p]) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ I, ‖f i‖ ≤ C) :
    ‖∑ i ∈ I, f i‖ ≤ C := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hC
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (hf a (Finset.mem_insert_self a I))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma padicInt_sub_toZModPow_norm {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) (n : ℕ) :
    ‖(a : ℚ_[p]) - (((a.toZModPow n).val : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
  have hker : a - ((a.toZModPow n).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_self]
  have hle := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr hker
  rw [← PadicInt.norm_coe, PadicInt.coe_sub, PadicInt.coe_natCast] at hle
  rwa [Rat.cast_natCast]

private lemma exists_intCast_of_mem_invPrime_of_norm_le_one (p : ℕ) [hp : Fact p.Prime]
    {q : ℚ} (hq1 : q ∈ Rat.addSubgroupInvPrime p) (hq2 : ‖(q : ℚ_[p])‖ ≤ 1) :
    ∃ z : ℤ, q = z := by
  obtain ⟨a, n, rfl⟩ := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.1).mp hq1
  have hpq : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.1.ne_zero)
  have hpp : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.1.ne_zero)
  have ha_norm : ‖(a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
    rw [PadicInt.norm_intCast_eq_padic_norm,
      show (a : ℚ_[p]) = (((a : ℚ) / (p : ℚ) ^ n : ℚ) : ℚ_[p]) * (p : ℚ_[p]) ^ n by
        push_cast; rw [div_mul_cancel₀ _ hpp],
      norm_mul, norm_pow, Padic.norm_p, inv_pow, zpow_neg, zpow_natCast]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (by positivity) n)) hq2
  obtain ⟨z, hz⟩ := (PadicInt.norm_int_le_pow_iff_dvd).mp ha_norm
  exact ⟨z, by rw [hz]; push_cast; rw [mul_div_cancel_left₀ _ hpq]⟩

private lemma padicNorm_le_one_of_mem_addSubgroupInvPrimes_ne (p : ℕ) [hp : Fact p.Prime]
    {r : ℚ} (hr : r ∈ Rat.addSubgroupInvPrimes {q : ℕ | q ≠ p}) : ‖(r : ℚ_[p])‖ ≤ 1 := by
  have hcop : p.Coprime r.den := hp.1.coprime_iff_not_dvd.mpr fun hd ↦ (hr p hp.1 hd) rfl
  have hden_norm : ‖(r.den : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop
  have hnum_norm : ‖(r.num : ℚ_[p])‖ ≤ 1 := by
    simpa only [PadicInt.norm_intCast_eq_padic_norm] using (r.num : ℤ_[p]).norm_le_one
  have hr_eq : (r : ℚ_[p]) = (r.num : ℚ_[p]) / (r.den : ℚ_[p]) := by
    conv_lhs => rw [← Rat.num_div_den r]
    push_cast; rfl
  rw [hr_eq, norm_div, hden_norm, div_one]; exact hnum_norm

private lemma rat_mul_den' (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  conv_lhs => arg 1; rw [← Rat.num_div_den q]
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]

private lemma exists_common_generator_addSubgroup_rat (R : AddSubgroup ℚ) (r₁ r₂ : R) :
    ∃ r₀ : R, ∃ m₁ m₂ : ℤ, r₁ = m₁ • r₀ ∧ r₂ = m₂ • r₀ := by
  let D : ℕ := r₁.1.den * r₂.1.den
  let A₁ : ℤ := r₁.1.num * (r₂.1.den : ℤ)
  let A₂ : ℤ := r₂.1.num * (r₁.1.den : ℤ)
  have hq1 : (A₁ : ℚ) / (D : ℚ) = r₁.1 := by
    dsimp [A₁, D]; push_cast
    rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr r₂.1.den_nz), Rat.num_div_den]
  have hq2 : (A₂ : ℚ) / (D : ℚ) = r₂.1 := by
    dsimp [A₂, D]; push_cast
    rw [mul_comm (r₁.1.den : ℚ) (r₂.1.den : ℚ),
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr r₁.1.den_nz), Rat.num_div_den]
  let d : ℕ := Int.gcd A₁ A₂
  let r₀ : R := Int.gcdA A₁ A₂ • r₁ + Int.gcdB A₁ A₂ • r₂
  have hr0 : (r₀ : ℚ) = (d : ℚ) / (D : ℚ) := by
    simp only [r₀, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, zsmul_eq_mul]
    rw [← hq1, ← hq2]
    have hbez : (d : ℤ) = A₁ * Int.gcdA A₁ A₂ + A₂ * Int.gcdB A₁ A₂ := Int.gcd_eq_gcd_ab A₁ A₂
    calc (Int.gcdA A₁ A₂ : ℚ) * ((A₁ : ℚ) / (D : ℚ)) +
          (Int.gcdB A₁ A₂ : ℚ) * ((A₂ : ℚ) / (D : ℚ))
        = ((A₁ * Int.gcdA A₁ A₂ + A₂ * Int.gcdB A₁ A₂ : ℤ) : ℚ) / (D : ℚ) := by push_cast; ring
      _ = (d : ℚ) / (D : ℚ) := by rw [← hbez, Int.cast_natCast]
  obtain ⟨m₁, hm₁⟩ := Int.gcd_dvd_left (a := A₁) (b := A₂)
  obtain ⟨m₂, hm₂⟩ := Int.gcd_dvd_right (a := A₁) (b := A₂)
  refine ⟨r₀, m₁, m₂, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    · simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul, hr0]
      first | (rw [← hq1, hm₁]; push_cast; ring) | (rw [← hq2, hm₂]; push_cast; ring)

private lemma zmultiples_eq_of_nonzero_subgroup_int {K : AddSubgroup ℤ} (hK : K ≠ ⊥) :
    ∃ d : ℤ, 0 < d ∧ K = AddSubgroup.zmultiples d := by
  have : IsAddCyclic K := AddSubgroup.isAddCyclic K
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := K)
  have hg0 : g.1 ≠ 0 := fun h0 ↦ hK (eq_bot_iff.mpr fun x hx ↦ by
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    simpa [h0] using (congrArg Subtype.val hm).symm)
  let d : ℤ := (g.1.natAbs : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hg0)
  have hd_mem : d ∈ K := by
    rcases Int.natAbs_eq g.1 with h | h <;>
      [exact (show d = g.1 from h.symm) ▸ g.2;
       exact (show d = -g.1 by linarith) ▸ K.neg_mem g.2]
  refine ⟨d, hd_pos, le_antisymm (fun z hz ↦ ?_) (AddSubgroup.zmultiples_le.mpr hd_mem)⟩
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨z, hz⟩)
  have hmz : m • g.1 = z := by simpa using congrArg Subtype.val hm
  rcases Int.natAbs_eq g.1 with h | h
  · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by rw [← hmz, h]⟩
  · refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, ?_⟩
    rw [← hmz, zsmul_eq_mul, zsmul_eq_mul, h]
    dsimp [d]
    ring

private lemma exists_exact_prime_power_dvd {q : ℕ} (hq : q.Prime) {N : ℤ} (hN : N ≠ 0) :
    ∃ t : ℕ, (q ^ t : ℤ) ∣ N ∧ ¬ ((q ^ (t + 1) : ℤ) ∣ N) := by
  have : Fact q.Prime := ⟨hq⟩
  have hM0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  exact ⟨multiplicity q N.natAbs, Int.natCast_dvd.mpr (pow_multiplicity_dvd q N.natAbs),
    fun hd ↦ pow_succ_multiplicity_not_dvd hM0 (Int.natCast_dvd.mp hd)⟩

end Helpers

section FuchsMatrixDefinition

/-- The $k$-th standard basis vector in $\mathbb{Q}^n$. -/
def stdBasis (n : ℕ) (k : Fin n) : Fin n → ℚ := Pi.single k (1 : ℚ)

/-- Definitional formula for `stdBasis`. -/
theorem stdBasis_def (n : ℕ) (k : Fin n) : stdBasis n k = Pi.single k (1 : ℚ) := by rfl

/-- Coordinate evaluation of `stdBasis`. -/
@[simp, grind =]
theorem stdBasis_apply (n : ℕ) (k j : Fin n) :
    stdBasis n k j = if j = k then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

/-- The $n$-th rational approximation generator $x_{i, n} \in \mathbb{Q}^{r+s}$ associated to
row $i \in \mathrm{Fin}\,r$ of a matrix $\pi \in \mathbb{Z}_p^{r \times s}$. -/
noncomputable def fuchsApprox (p : ℕ) [Fact p.Prime] {r s : ℕ} (π : Fin r → Fin s → ℤ_[p])
    (i : Fin r) (n : ℕ) : Fin (r + s) → ℚ :=
  Fin.addCases (fun i' ↦ if i' = i then (p : ℚ)⁻¹ ^ n else 0)
    (fun j ↦ (((π i j).toZModPow n).val : ℚ) / (p : ℚ) ^ n)

/-- Coordinate evaluation of `fuchsApprox` on the top block `Fin.castAdd s i'`. -/
@[simp, grind =]
theorem fuchsApprox_castAdd (p : ℕ) [Fact p.Prime] {r s : ℕ} (π : Fin r → Fin s → ℤ_[p])
    (i : Fin r) (n : ℕ) (i' : Fin r) :
    fuchsApprox p π i n (Fin.castAdd s i') = if i' = i then (p : ℚ)⁻¹ ^ n else 0 := by
  simp [fuchsApprox]

/-- Coordinate evaluation of `fuchsApprox` on the bottom block `Fin.natAdd r j`. -/
@[simp, grind =]
theorem fuchsApprox_natAdd (p : ℕ) [Fact p.Prime] {r s : ℕ} (π : Fin r → Fin s → ℤ_[p])
    (i : Fin r) (n : ℕ) (j : Fin s) :
    fuchsApprox p π i n (Fin.natAdd r j) = (((π i j).toZModPow n).val : ℚ) / (p : ℚ) ^ n := by
  simp [fuchsApprox]

/-- At `n = 0`, `fuchsApprox p π i 0` equals `stdBasis (r + s) (Fin.castAdd s i)`. -/
@[simp]
theorem fuchsApprox_zero (p : ℕ) [Fact p.Prime] {r s : ℕ} (π : Fin r → Fin s → ℤ_[p])
    (i : Fin r) :
    fuchsApprox p π i 0 = stdBasis (r + s) (Fin.castAdd s i) := by
  ext k
  refine Fin.addCases (fun i' ↦ by simp [stdBasis_apply, Fin.castAdd_inj]) (fun j ↦ ?_) k
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  rw [fuchsApprox_natAdd, Subsingleton.elim ((π i j).toZModPow 0) 0, ZMod.val_zero,
    Nat.cast_zero, zero_div, stdBasis_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm (fin_castAdd_ne_natAdd i j)]

/-- The Fuchs–Corner matrix group $G(p, r, s, \pi) \le \mathbb{Q}^{r + s}$ generated by all
standard basis vectors and all rational approximation generators `fuchsApprox p π i n`. -/
noncomputable def FuchsMatrixGroup (p : ℕ) [Fact p.Prime] (r s : ℕ) (π : Fin r → Fin s → ℤ_[p]) :
    AddSubgroup (Fin (r + s) → ℚ) :=
  AddSubgroup.closure
    (Set.range (stdBasis (r + s)) ∪ Set.range (fun in_ : Fin r × ℕ ↦ fuchsApprox p π in_.1 in_.2))

/-- Definitional formula for `FuchsMatrixGroup`. -/
theorem fuchsMatrixGroup_def (p : ℕ) [Fact p.Prime] (r s : ℕ) (π : Fin r → Fin s → ℤ_[p]) :
    FuchsMatrixGroup p r s π = AddSubgroup.closure
      (Set.range (stdBasis (r + s)) ∪
        Set.range (fun in_ : Fin r × ℕ ↦ fuchsApprox p π in_.1 in_.2)) := by rfl

/-- Every standard basis vector belongs to `FuchsMatrixGroup p r s π`. -/
theorem stdBasis_mem_fuchsMatrixGroup (p : ℕ) [Fact p.Prime] {r s : ℕ}
    (π : Fin r → Fin s → ℤ_[p]) (k : Fin (r + s)) :
    stdBasis (r + s) k ∈ FuchsMatrixGroup p r s π :=
  AddSubgroup.subset_closure (Or.inl ⟨k, rfl⟩)

/-- Every approximation generator `fuchsApprox p π i n` belongs to `FuchsMatrixGroup p r s π`. -/
theorem fuchsApprox_mem_fuchsMatrixGroup (p : ℕ) [Fact p.Prime] {r s : ℕ}
    (π : Fin r → Fin s → ℤ_[p]) (i : Fin r) (n : ℕ) :
    fuchsApprox p π i n ∈ FuchsMatrixGroup p r s π :=
  AddSubgroup.subset_closure (Or.inr ⟨(i, n), rfl⟩)

/-- Every integer vector belongs to `FuchsMatrixGroup p r s π`. -/
theorem intVec_mem_fuchsMatrixGroup (p : ℕ) [Fact p.Prime] {r s : ℕ}
    (π : Fin r → Fin s → ℤ_[p]) (v : Fin (r + s) → ℤ) :
    (fun k ↦ (v k : ℚ)) ∈ FuchsMatrixGroup p r s π := by
  have hv : (fun k ↦ (v k : ℚ)) = ∑ k : Fin (r + s), v k • stdBasis (r + s) k := by
    ext j; simp [stdBasis_apply, zsmul_eq_mul]
  rw [hv]
  exact sum_mem fun k _ ↦
    (FuchsMatrixGroup p r s π).zsmul_mem (stdBasis_mem_fuchsMatrixGroup p π k) (v k)

end FuchsMatrixDefinition

section PadicCharacterization

private def fuchsPadicSubgroup (p : ℕ) [Fact p.Prime] {r s : ℕ} (π : Fin r → Fin s → ℤ_[p]) :
    AddSubgroup (Fin (r + s) → ℚ) where
  carrier := {x : Fin (r + s) → ℚ |
    (∀ k : Fin (r + s), x k ∈ Rat.addSubgroupInvPrime p) ∧
    (∀ j : Fin s, ‖(x (Fin.natAdd r j) : ℚ_[p]) -
      ∑ i : Fin r, (x (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])‖ ≤ 1)}
  zero_mem' := ⟨fun _ ↦ (Rat.addSubgroupInvPrime p).zero_mem, fun _ ↦ by simp⟩
  add_mem' {x y} hx hy := by
    refine ⟨fun k ↦ (Rat.addSubgroupInvPrime p).add_mem (hx.1 k) (hy.1 k), fun j ↦ ?_⟩
    have heq : ((x + y) (Fin.natAdd r j) : ℚ_[p]) -
          ∑ i : Fin r, ((x + y) (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p]) =
        ((x (Fin.natAdd r j) : ℚ_[p]) -
          ∑ i : Fin r, (x (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])) +
        ((y (Fin.natAdd r j) : ℚ_[p]) -
          ∑ i : Fin r, (y (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])) := by
      simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]; ring
    rw [heq]; exact (Padic.nonarchimedean _ _).trans (max_le (hx.2 j) (hy.2 j))
  neg_mem' {x} hx := by
    refine ⟨fun k ↦ (Rat.addSubgroupInvPrime p).neg_mem (hx.1 k), fun j ↦ ?_⟩
    have heq : ((-x) (Fin.natAdd r j) : ℚ_[p]) -
          ∑ i : Fin r, ((-x) (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p]) =
        -((x (Fin.natAdd r j) : ℚ_[p]) -
          ∑ i : Fin r, (x (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])) := by
      simp only [Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]; ring
    rw [heq, norm_neg]; exact hx.2 j

/-- Exact $p$-adic membership criterion for `FuchsMatrixGroup p r s π`: an element
$x \in \mathbb{Q}^{r+s}$ belongs to `FuchsMatrixGroup p r s π` iff all coordinates lie in
$\mathbb{Z}[1/p]$ and $x_{r+j} - \sum_i x_i \pi_{ij} \in \mathbb{Z}_p$ for every
$j \in \mathrm{Fin}\,s$. -/
theorem mem_fuchsMatrixGroup_iff (p : ℕ) [hp : Fact p.Prime] {r s : ℕ}
    (π : Fin r → Fin s → ℤ_[p]) (x : Fin (r + s) → ℚ) :
    x ∈ FuchsMatrixGroup p r s π ↔
      (∀ k : Fin (r + s), x k ∈ Rat.addSubgroupInvPrime p) ∧
      (∀ j : Fin s, ‖(x (Fin.natAdd r j) : ℚ_[p]) -
        ∑ i : Fin r, (x (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])‖ ≤ 1) := by
  change x ∈ FuchsMatrixGroup p r s π ↔ x ∈ fuchsPadicSubgroup p π
  constructor
  · intro hx
    have hle : FuchsMatrixGroup p r s π ≤ fuchsPadicSubgroup p π := by
      rw [fuchsMatrixGroup_def, AddSubgroup.closure_le]
      rintro y (⟨k, rfl⟩ | ⟨⟨i, n⟩, rfl⟩)
      · refine ⟨fun m ↦ ?_, fun j ↦ ?_⟩
        · rw [stdBasis_apply]; split_ifs
          · exact Rat.intCast_mem_addSubgroupInvPrimes {p} 1
          · exact (Rat.addSubgroupInvPrime p).zero_mem
        · rw [sub_eq_add_neg]
          refine (Padic.nonarchimedean _ _).trans (max_le
            (by rw [stdBasis_apply]; split_ifs <;> simp) ?_)
          rw [norm_neg]
          refine padic_norm_sum_le Finset.univ _ zero_le_one fun i _ ↦ ?_
          rw [norm_mul, stdBasis_apply]; split_ifs <;> simp [(π i j).norm_le_one]
      · refine ⟨fun m ↦ ?_, fun j ↦ ?_⟩
        · dsimp only
          refine Fin.addCases (fun i' ↦ ?_) (fun j ↦ ?_) m
          · rw [fuchsApprox_castAdd]; split_ifs
            · rw [inv_pow]; exact Rat.inv_natCast_pow_mem_addSubgroupInvPrime hp.1 n
            · exact (Rat.addSubgroupInvPrime p).zero_mem
          · rw [fuchsApprox_natAdd]
            exact (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.1).mpr
              ⟨(((π i j).toZModPow n).val : ℤ), n, by push_cast; rfl⟩
        · dsimp only
          have hsum_eq : (∑ i' : Fin r,
              (fuchsApprox p π i n (Fin.castAdd s i') : ℚ_[p]) * (π i' j : ℚ_[p])) =
              ((p : ℚ_[p]) ^ n)⁻¹ * (π i j : ℚ_[p]) := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro i' _ hne; simp [hne]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hsum_eq, fuchsApprox_natAdd]
          have hdiff_eq : ((((((π i j).toZModPow n).val : ℚ) / (p : ℚ) ^ n : ℚ) : ℚ_[p]) -
                ((p : ℚ_[p]) ^ n)⁻¹ * (π i j : ℚ_[p])) =
              (((((π i j).toZModPow n).val : ℚ) : ℚ_[p]) - (π i j : ℚ_[p])) /
                (p : ℚ_[p]) ^ n := by
            rw [Rat.cast_div, Rat.cast_pow,
              show ((p : ℚ) : ℚ_[p]) = (p : ℚ_[p]) from Rat.cast_natCast p,
              sub_div, inv_mul_eq_div]
          rw [hdiff_eq, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul, norm_sub_rev]
          have hpow_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast hp.1.pos) n
          calc ‖(π i j : ℚ_[p]) - ((((π i j).toZModPow n).val : ℚ) : ℚ_[p])‖ * (p : ℝ) ^ n
              ≤ (p : ℝ) ^ (-n : ℤ) * (p : ℝ) ^ n :=
                  mul_le_mul_of_nonneg_right (padicInt_sub_toZModPow_norm (π i j) n) hpow_pos.le
            _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ hpow_pos.ne']
    exact hle hx
  · rintro ⟨hinv, hnorm⟩
    choose a n ha using fun k : Fin (r + s) ↦
      (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.1).mp (hinv k)
    let N : ℕ := Finset.univ.sup n
    let a' : Fin (r + s) → ℤ := fun k ↦ (p : ℤ) ^ (N - n k) * a k
    have hx_eq : ∀ k : Fin (r + s), x k = (a' k : ℚ) / (p : ℚ) ^ N := fun k ↦ by
      have hle : n k ≤ N := Finset.le_sup (Finset.mem_univ k)
      have hpn : (p : ℚ) ^ (N - n k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.1.ne_zero)
      rw [ha k]; dsimp [a']; push_cast
      conv_rhs => arg 2; rw [← Nat.sub_add_cancel hle, pow_add]
      rw [mul_div_mul_left _ _ hpn]
    let c : Fin r → ℤ := fun i ↦ a' (Fin.castAdd s i)
    let e : Fin s → ℤ := fun j ↦ a' (Fin.natAdd r j)
    have hd_exists : ∀ j : Fin s, ∃ d : ℤ, e j = (p ^ N : ℤ) * d +
        ∑ i : Fin r, c i * (((π i j).toZModPow N).val : ℤ) := fun j ↦ by
      let Δ : ℤ_[p] := (e j : ℤ_[p]) - ∑ i : Fin r, (c i : ℤ_[p]) * π i j
      have hΔ_norm : ‖Δ‖ ≤ (p : ℝ) ^ (-N : ℤ) := by
        rw [← PadicInt.norm_coe]
        have hpn0 : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.1.ne_zero)
        have hcoe : ∀ k, (a' k : ℚ_[p]) = (p : ℚ_[p]) ^ N * (x k : ℚ_[p]) := fun k ↦ by
          rw [hx_eq k]; push_cast; rw [mul_div_cancel₀ _ hpn0]
        have hΔ_coe : (Δ : ℚ_[p]) = (p : ℚ_[p]) ^ N * ((x (Fin.natAdd r j) : ℚ_[p]) -
            ∑ i : Fin r, (x (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])) := by
          simp only [Δ, PadicInt.coe_sub, PadicInt.coe_intCast, PadicInt.coe_sum,
            PadicInt.coe_mul, e, c, hcoe, mul_sub, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hΔ_coe, norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
        exact mul_le_of_le_one_right (zpow_nonneg (by exact_mod_cast hp.1.pos.le) _) (hnorm j)
      have hmod : PadicInt.toZModPow N Δ = 0 := by
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
        exact (PadicInt.norm_le_pow_iff_mem_span_pow Δ N).mp hΔ_norm
      have hmod_eq : (e j : ZMod (p ^ N)) =
          ((∑ i : Fin r, c i * (((π i j).toZModPow N).val : ℤ) : ℤ) : ZMod (p ^ N)) := by
        simp only [Δ, map_sub, map_intCast, map_sum, map_mul, sub_eq_zero] at hmod
        rw [hmod]; push_cast
        exact Finset.sum_congr rfl fun i _ ↦ by rw [ZMod.natCast_zmod_val]
      obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod_eq.symm
      push_cast at hd; exact ⟨d, by linarith⟩
    choose d hd using hd_exists
    have hx_decomp : x = (∑ i : Fin r, c i • fuchsApprox p π i N) +
        (∑ j : Fin s, d j • stdBasis (r + s) (Fin.natAdd r j)) := by
      ext k
      have hpt : ∀ (m : ℤ) (v : Fin (r + s) → ℚ) (q : Fin (r + s)),
          (m • v) q = (m : ℚ) * v q := fun _ _ _ ↦ rfl
      refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
      · simp only [Pi.add_apply, Finset.sum_apply, hpt]
        have hsum_d : (∑ j : Fin s, (d j : ℚ) *
            stdBasis (r + s) (Fin.natAdd r j) (Fin.castAdd s i')) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [stdBasis_apply, fin_castAdd_ne_natAdd i' j]
        rw [hsum_d, add_zero, Finset.sum_eq_single i']
        · simp only [fuchsApprox_castAdd, ↓reduceIte, hx_eq (Fin.castAdd s i'), div_eq_mul_inv]
          dsimp [c]; ring
        · intro i _ hne; simp [hne.symm]
        · intro hi'; exact absurd (Finset.mem_univ i') hi'
      · simp only [Pi.add_apply, Finset.sum_apply, hpt]
        have hsum_d : (∑ j : Fin s, (d j : ℚ) *
            stdBasis (r + s) (Fin.natAdd r j) (Fin.natAdd r j')) = (d j' : ℚ) := by
          rw [Finset.sum_eq_single j'] <;> simp (config := { contextual := true }) [eq_comm]
        rw [hsum_d, hx_eq (Fin.natAdd r j')]
        simp_rw [fuchsApprox_natAdd]
        change (e j' : ℚ) / (p : ℚ) ^ N =
          (∑ i : Fin r, (c i : ℚ) * ((((π i j').toZModPow N).val : ℚ) / (p : ℚ) ^ N)) +
          (d j' : ℚ)
        have hpn0 : (p : ℚ) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.1.ne_zero)
        have hdj_q : (e j' : ℚ) = ((p : ℚ) ^ N) * (d j' : ℚ) +
            ∑ i : Fin r, (c i : ℚ) * (((π i j').toZModPow N).val : ℚ) := by
          exact_mod_cast hd j'
        simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
        rw [← div_eq_mul_inv, div_eq_iff hpn0, add_mul, mul_assoc, inv_mul_cancel₀ hpn0, mul_one,
          hdj_q]; ring
    rw [hx_decomp]
    exact (FuchsMatrixGroup p r s π).add_mem
      (sum_mem fun i _ ↦ (FuchsMatrixGroup p r s π).zsmul_mem
        (fuchsApprox_mem_fuchsMatrixGroup p π i N) (c i))
      (sum_mem fun j _ ↦ (FuchsMatrixGroup p r s π).zsmul_mem
        (stdBasis_mem_fuchsMatrixGroup p π (Fin.natAdd r j)) (d j))

end PadicCharacterization

section RatScaleSubgroup

/-- The localized additive subgroup $R \cdot G = \langle \{r \cdot x \mid r \in R, x \in G\}
\rangle \le \mathbb{Q}^n$ for $R \le \mathbb{Q}$ and $G \le \mathbb{Q}^n$. -/
def ratScaleSubgroup {n : ℕ} (R : AddSubgroup ℚ) (G : AddSubgroup (Fin n → ℚ)) :
    AddSubgroup (Fin n → ℚ) :=
  AddSubgroup.closure {y : Fin n → ℚ | ∃ r ∈ R, ∃ x ∈ G, y = r • x}

/-- Definitional formula for `ratScaleSubgroup`. -/
theorem ratScaleSubgroup_def {n : ℕ} (R : AddSubgroup ℚ) (G : AddSubgroup (Fin n → ℚ)) :
    ratScaleSubgroup R G =
      AddSubgroup.closure {y : Fin n → ℚ | ∃ r ∈ R, ∃ x ∈ G, y = r • x} := by rfl

/-- Scalar multiples `r • x` for `r ∈ R` and `x ∈ G` lie in `ratScaleSubgroup R G`. -/
theorem smul_mem_ratScaleSubgroup {n : ℕ} {R : AddSubgroup ℚ} {G : AddSubgroup (Fin n → ℚ)}
    {r : ℚ} (hr : r ∈ R) {x : Fin n → ℚ} (hx : x ∈ G) :
    r • x ∈ ratScaleSubgroup R G :=
  AddSubgroup.subset_closure ⟨r, hr, x, hx, rfl⟩

/-- When `1 ∈ R`, `G ≤ ratScaleSubgroup R G`. -/
theorem le_ratScaleSubgroup_of_one_mem {n : ℕ} {R : AddSubgroup ℚ} (h1 : (1 : ℚ) ∈ R)
    (G : AddSubgroup (Fin n → ℚ)) : G ≤ ratScaleSubgroup R G :=
  fun x hx ↦ (one_smul ℚ x) ▸ smul_mem_ratScaleSubgroup h1 hx

/-- Every element of `ratScaleSubgroup R G` is a single pure scalar multiple `r • x` with
`r ∈ R` and `x ∈ G`. -/
theorem mem_ratScaleSubgroup_iff {n : ℕ} (R : AddSubgroup ℚ) (G : AddSubgroup (Fin n → ℚ))
    (y : Fin n → ℚ) :
    y ∈ ratScaleSubgroup R G ↔ ∃ r ∈ R, ∃ x ∈ G, y = r • x := by
  let S : AddSubgroup (Fin n → ℚ) :=
    { carrier := {y : Fin n → ℚ | ∃ r ∈ R, ∃ x ∈ G, y = r • x}
      zero_mem' := ⟨0, R.zero_mem, 0, G.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨r₁, hr₁, x₁, hx₁, rfl⟩ ⟨r₂, hr₂, x₂, hx₂, rfl⟩
        obtain ⟨r₀, m₁, m₂, hm₁, hm₂⟩ :=
          exists_common_generator_addSubgroup_rat R ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
        refine ⟨r₀.1, r₀.2, m₁ • x₁ + m₂ • x₂, G.add_mem (G.zsmul_mem hx₁ m₁)
          (G.zsmul_mem hx₂ m₂), ?_⟩
        have hr1 : r₁ = (m₁ : ℚ) * r₀.1 := by
          simpa [zsmul_eq_mul] using congrArg Subtype.val hm₁
        have hr2 : r₂ = (m₂ : ℚ) * r₀.1 := by
          simpa [zsmul_eq_mul] using congrArg Subtype.val hm₂
        rw [hr1, hr2, smul_add, mul_smul, mul_smul, ← Int.cast_smul_eq_zsmul ℚ,
          ← Int.cast_smul_eq_zsmul ℚ]
        simp only [smul_smul, mul_comm (r₀.1 : ℚ)]
      neg_mem' := by
        rintro _ ⟨r, hr, x, hx, rfl⟩
        exact ⟨-r, R.neg_mem hr, x, hx, by simp⟩ }
  change y ∈ ratScaleSubgroup R G ↔ y ∈ S
  refine ⟨fun hy ↦ ?_, fun ⟨r, hr, x, hx, h⟩ ↦ h ▸ smul_mem_ratScaleSubgroup hr hx⟩
  exact (AddSubgroup.closure_le S).mpr (fun _ h ↦ h) hy

private lemma tensor_eq_pure_of_ratSubgroup {n : ℕ} (R : AddSubgroup ℚ)
    (G : AddSubgroup (Fin n → ℚ)) (z : R ⊗[ℤ] G) :
    ∃ (r : R) (g : G), z = r ⊗ₜ[ℤ] g := by
  induction z using TensorProduct.inductionOn with
  | tmul r g => exact ⟨r, g, rfl⟩
  | add z₁ z₂ hz₁ hz₂ =>
    rcases hz₁ with ⟨r₁, g₁, rfl⟩
    rcases hz₂ with ⟨r₂, g₂, rfl⟩
    obtain ⟨r₀, m₁, m₂, hm₁, hm₂⟩ := exists_common_generator_addSubgroup_rat R r₁ r₂
    refine ⟨r₀, m₁ • g₁ + m₂ • g₂, ?_⟩
    conv_lhs => rw [hm₁, hm₂]
    rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_add]

/-- Canonical additive isomorphism
$R \otimes_{\mathbb{Z}} G \simeq^+ \mathrm{ratScaleSubgroup}\,R\,G$ sending $r \otimes g$ to
$r \cdot g$. -/
noncomputable def ratScaleEquivTensor {n : ℕ} (R : AddSubgroup ℚ)
    (G : AddSubgroup (Fin n → ℚ)) :
    (R ⊗[ℤ] G) ≃+ ratScaleSubgroup R G := by
  let bil : R →ₗ[ℤ] G →ₗ[ℤ] ratScaleSubgroup R G :=
    { toFun := fun r ↦
        { toFun := fun g ↦ ⟨(r : ℚ) • (g : Fin n → ℚ), smul_mem_ratScaleSubgroup r.2 g.2⟩
          map_add' := fun g₁ g₂ ↦ Subtype.ext (by simp [smul_add])
          map_smul' := fun m g ↦ Subtype.ext (by
            simp only [AddSubgroup.coe_zsmul, RingHom.id_apply]
            rw [← Int.cast_smul_eq_zsmul ℚ, smul_comm, Int.cast_smul_eq_zsmul ℚ]) }
      map_add' := fun r₁ r₂ ↦ by ext g k; simp [add_smul]
      map_smul' := fun m r ↦ by
        ext g k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, AddSubgroup.coe_zsmul, zsmul_eq_mul,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply]
        ring }
  let φ : (R ⊗[ℤ] G) →+ ratScaleSubgroup R G := (TensorProduct.lift bil).toAddMonoidHom
  refine AddEquiv.ofBijective φ ⟨fun z₁ z₂ h ↦ ?_, fun y ↦ ?_⟩
  · have hsub : φ (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨r, g, hrg⟩ := tensor_eq_pure_of_ratSubgroup R G (z₁ - z₂)
    rw [hrg] at hsub
    rcases smul_eq_zero.mp (congrArg Subtype.val hsub) with hr0 | hg0
    · have hr_z : r = 0 := Subtype.ext hr0
      rw [hr_z, TensorProduct.zero_tmul] at hrg; exact sub_eq_zero.mp hrg
    · have hg_z : g = 0 := Subtype.ext hg0
      rw [hg_z, TensorProduct.tmul_zero] at hrg; exact sub_eq_zero.mp hrg
  · obtain ⟨r, hr, g, hg, hy⟩ := (mem_ratScaleSubgroup_iff R G y.1).mp y.2
    exact ⟨⟨r, hr⟩ ⊗ₜ[ℤ] ⟨g, hg⟩, Subtype.ext hy.symm⟩

/-- Evaluation of `ratScaleEquivTensor` on a pure tensor $r \otimes g$. -/
@[simp, grind =]
theorem ratScaleEquivTensor_tmul {n : ℕ} (R : AddSubgroup ℚ) (G : AddSubgroup (Fin n → ℚ))
    (r : R) (g : G) :
    (ratScaleEquivTensor R G (r ⊗ₜ[ℤ] g) : Fin n → ℚ) = (r : ℚ) • (g : Fin n → ℚ) := by rfl

/-- Every `ratScaleSubgroup (AddSubgroup.zmultiples 1) G` equals `G`. -/
@[simp]
theorem ratScaleSubgroup_zmultiples_one {n : ℕ} (G : AddSubgroup (Fin n → ℚ)) :
    ratScaleSubgroup (AddSubgroup.zmultiples (1 : ℚ)) G = G := by
  ext y; rw [mem_ratScaleSubgroup_iff]
  refine ⟨?_, fun hy ↦ ⟨1, AddSubgroup.mem_zmultiples 1, y, hy, (one_smul ℚ y).symm⟩⟩
  rintro ⟨r, hr, x, hx, rfl⟩
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hr
  simpa [zsmul_eq_mul, Int.cast_smul_eq_zsmul] using G.zsmul_mem hx m

end RatScaleSubgroup

section RankAndHomogeneity

private lemma exists_denom_clearing_stdBasis {n : ℕ} {H : AddSubgroup (Fin n → ℚ)}
    (hH : ∀ k : Fin n, stdBasis n k ∈ H) (x : H) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : Fin n → ℤ,
      (D : ℤ) • x = ∑ k : Fin n, a k • ⟨stdBasis n k, hH k⟩ ∧
      ∀ k : Fin n, (a k : ℚ) / (D : ℚ) = x.1 k := by
  let D : ℕ := ∏ k : Fin n, (x.1 k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (x.1 k).den_pos
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let m : Fin n → ℕ := fun k ↦ D / (x.1 k).den
  let a : Fin n → ℤ := fun k ↦ (m k : ℤ) * (x.1 k).num
  have hmul : ∀ k : Fin n, (a k : ℚ) = (D : ℚ) * x.1 k := fun k ↦ by
    have hdiv : (m k : ℚ) * ((x.1 k).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
    calc (a k : ℚ) = (m k : ℚ) * (x.1 k).num := by dsimp [a]; rw [Int.cast_mul, Int.cast_natCast]
      _ = (m k : ℚ) * (x.1 k * ((x.1 k).den : ℚ)) := by rw [rat_mul_den']
      _ = ((m k : ℚ) * ((x.1 k).den : ℚ)) * x.1 k := by ring
      _ = (D : ℚ) * x.1 k := by rw [hdiv]
  refine ⟨D, hD_pos, a, ?_, fun k ↦ by rw [hmul k, mul_div_cancel_left₀ _ hDq]⟩
  ext j
  have hcoe_sum : ((∑ k : Fin n, a k • (⟨stdBasis n k, hH k⟩ : H) : H) : Fin n → ℚ) =
      ∑ k : Fin n, (a k : ℚ) • stdBasis n k := by
    rw [← H.coe_subtype, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Int.cast_smul_eq_zsmul]
  rw [AddSubgroup.coe_zsmul, hcoe_sum, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
    Finset.sum_apply, Finset.sum_eq_single j]
  · simp [hmul j]
  · intro k _ hne; simp [stdBasis_apply, hne.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Any additive subgroup $H \le \mathbb{Q}^n$ containing all standard basis vectors has rational
rank $n$. -/
theorem ratRank_eq_of_stdBasis_mem {n : ℕ} {H : AddSubgroup (Fin n → ℚ)}
    (hH : ∀ k : Fin n, stdBasis n k ∈ H) :
    AddCommGroup.ratRank H = n := by
  let eBasis : Fin n → H := fun k ↦ ⟨stdBasis n k, hH k⟩
  let φ : (ℚ ⊗[ℤ] H) →ₗ[ℚ] (Fin n → ℚ) := LinearMap.liftBaseChange ℚ H.subtype.toIntLinearMap
  have hrep : ∀ z : ℚ ⊗[ℤ] H, z = ∑ k : Fin n, (φ z k) ⊗ₜ[ℤ] eBasis k := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q x =>
      obtain ⟨D, hD_pos, a, hx_mul, ha_rat⟩ := exists_denom_clearing_stdBasis hH x
      have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      simp_rw [show ∀ k, φ (q ⊗ₜ[ℤ] x) k = q * x.1 k from fun k ↦ by
        simp [φ, LinearMap.liftBaseChange_tmul]]
      calc q ⊗ₜ[ℤ] x = ((D : ℤ) • (q / (D : ℚ))) ⊗ₜ[ℤ] x := by
            rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hDq]
        _ = (q / (D : ℚ)) ⊗ₜ[ℤ] (∑ k : Fin n, a k • eBasis k) := by
            rw [TensorProduct.smul_tmul, hx_mul]
        _ = ∑ k : Fin n, (q * x.1 k) ⊗ₜ[ℤ] eBasis k := by
            rw [TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul,
              mul_comm (a k : ℚ), div_mul_eq_mul_div, mul_div_assoc, ha_rat k]
    | add u v hu hv =>
      simp only [map_add, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      conv_lhs => rw [hu, hv]
  have hbij : Function.Bijective φ := by
    refine ⟨fun u v huv ↦ by rw [hrep u, hrep v, huv],
      fun w ↦ ⟨∑ k : Fin n, (w k) ⊗ₜ[ℤ] eBasis k, ?_⟩⟩
    ext j
    simp only [φ, map_sum, LinearMap.liftBaseChange_tmul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, eBasis, AddMonoidHom.coe_toIntLinearMap, AddSubgroup.coe_subtype]
    rw [Finset.sum_eq_single j] <;> simp (config := { contextual := true }) [eq_comm]
  rw [AddCommGroup.ratRank_def, (LinearEquiv.ofBijective φ hbij).finrank_eq,
    Module.finrank_fin_fun]

/-- `FuchsMatrixGroup p r s π` has rational rank $r + s$. -/
theorem ratRank_fuchsMatrixGroup (p : ℕ) [Fact p.Prime] (r s : ℕ) (π : Fin r → Fin s → ℤ_[p]) :
    AddCommGroup.ratRank (FuchsMatrixGroup p r s π) = r + s :=
  ratRank_eq_of_stdBasis_mem (stdBasis_mem_fuchsMatrixGroup p π)

/-- When `1 ∈ R`, `ratScaleSubgroup R (FuchsMatrixGroup p r s π)` has rational rank $r + s$. -/
theorem ratRank_ratScale_fuchsMatrixGroup (p : ℕ) [Fact p.Prime] {R : AddSubgroup ℚ}
    (hR1 : (1 : ℚ) ∈ R) (r s : ℕ) (π : Fin r → Fin s → ℤ_[p]) :
    AddCommGroup.ratRank (ratScaleSubgroup R (FuchsMatrixGroup p r s π)) = r + s :=
  ratRank_eq_of_stdBasis_mem fun k ↦
    le_ratScaleSubgroup_of_one_mem hR1 _ (stdBasis_mem_fuchsMatrixGroup p π k)

private lemma padic_norm_le_one_of_mem_ratScale_fuchsMatrixGroup (p : ℕ) [Fact p.Prime]
    {R : AddSubgroup ℚ} (hRp : R ≤ Rat.addSubgroupInvPrimes {q : ℕ | q ≠ p})
    {r s : ℕ} (π : Fin r → Fin s → ℤ_[p]) {y : Fin (r + s) → ℚ}
    (hy : y ∈ ratScaleSubgroup R (FuchsMatrixGroup p r s π)) (j : Fin s) :
    ‖(y (Fin.natAdd r j) : ℚ_[p]) -
      ∑ i : Fin r, (y (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨r₀, hr₀, g, hg, rfl⟩ := (mem_ratScaleSubgroup_iff R _ y).mp hy
  have heq : ((r₀ • g) (Fin.natAdd r j) : ℚ_[p]) -
        ∑ i : Fin r, ((r₀ • g) (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p]) =
      (r₀ : ℚ_[p]) * ((g (Fin.natAdd r j) : ℚ_[p]) -
        ∑ i : Fin r, (g (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])) := by
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, norm_mul]
  calc ‖(r₀ : ℚ_[p])‖ * ‖(g (Fin.natAdd r j) : ℚ_[p]) -
          ∑ i : Fin r, (g (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])‖
      ≤ 1 * 1 := mul_le_mul (padicNorm_le_one_of_mem_addSubgroupInvPrimes_ne p (hRp hr₀))
        (((mem_fuchsMatrixGroup_iff p π g).mp hg).2 j) (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma pHeight_ne_top_of_ratScale_fuchsMatrixGroup (p : ℕ) [hp : Fact p.Prime]
    {R : AddSubgroup ℚ} (hRp : R ≤ Rat.addSubgroupInvPrimes {q : ℕ | q ≠ p})
    {r s : ℕ} (hs : 0 < s) (π : Fin r → Fin s → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (fun k : Fin r × Fin s ↦ (π k.1 k.2 : ℚ_[p])))
    {x : ratScaleSubgroup R (FuchsMatrixGroup p r s π)} (hx : x ≠ 0) :
    pHeight (ratScaleSubgroup R (FuchsMatrixGroup p r s π)) p x ≠ ⊤ := by
  rw [ne_eq, pHeight_eq_top_iff]; intro hall
  have hzero_j : ∀ j : Fin s, (x.1 (Fin.natAdd r j) : ℚ_[p]) -
      ∑ i : Fin r, (x.1 (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p]) = 0 := fun j ↦ by
    by_contra hd0
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hd0)
    obtain ⟨y, hy⟩ := hall k
    have hpk0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.1.ne_zero)
    have hpp : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.1.ne_zero)
    have hcoe_y : ∀ m, (y.1 m : ℚ_[p]) = ((p : ℚ_[p]) ^ k)⁻¹ * (x.1 m : ℚ_[p]) := fun m ↦ by
      have hm := congrFun (congrArg Subtype.val hy) m
      simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow] at hm
      rw [(eq_inv_mul_iff_mul_eq₀ hpk0).mpr hm]; push_cast; rfl
    have hd_mul : (x.1 (Fin.natAdd r j) : ℚ_[p]) -
          ∑ i : Fin r, (x.1 (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p]) =
        (p : ℚ_[p]) ^ k * ((y.1 (Fin.natAdd r j) : ℚ_[p]) -
          ∑ i : Fin r, (y.1 (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])) := by
      simp only [hcoe_y, mul_sub, Finset.mul_sum]; congr 1
      · rw [← mul_assoc, mul_inv_cancel₀ hpp, one_mul]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpp,
          one_mul]
    have hd_le : ‖(x.1 (Fin.natAdd r j) : ℚ_[p]) -
        ∑ i : Fin r, (x.1 (Fin.castAdd s i) : ℚ_[p]) * (π i j : ℚ_[p])‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
      rw [hd_mul, norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact mul_le_of_le_one_right (zpow_nonneg (by positivity) _)
        (padic_norm_le_one_of_mem_ratScale_fuchsMatrixGroup p hRp π y.2 j)
    exact not_lt_of_ge hd_le hk
  have hpoly_zero : ∀ j : Fin s, MvPolynomial.C (x.1 (Fin.natAdd r j)) -
        ∑ i : Fin r, MvPolynomial.C (x.1 (Fin.castAdd s i)) * MvPolynomial.X (i, j) = 0 :=
    fun j ↦ (algebraicIndependent_iff_injective_aeval.mp hπ) (by
      simpa [map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        eq_ratCast] using hzero_j j)
  classical
  have hx_nat : ∀ j : Fin s, x.1 (Fin.natAdd r j) = 0 := fun j ↦ by
    simpa [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_zero_X] using
      congrArg (MvPolynomial.lcoeff ℚ 0) (hpoly_zero j)
  have hx_cast : ∀ i : Fin r, x.1 (Fin.castAdd s i) = 0 := fun i ↦ by
    let j₀ : Fin s := ⟨0, hs⟩
    let m₀ : Fin r × Fin s →₀ ℕ := Finsupp.single (i, j₀) 1
    have hc := congrArg (MvPolynomial.lcoeff ℚ m₀) (hpoly_zero j₀)
    have hne0 : (0 : Fin r × Fin s →₀ ℕ) ≠ m₀ := fun h ↦ by
      have := congrArg (· (i, j₀)) h; simp [m₀] at this
    simp only [map_sub, map_sum, map_zero, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C,
      hne0, ↓reduceIte, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, zero_sub,
      neg_eq_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa [m₀] using hc
    · intro i' _ hne
      have hne' : Finsupp.single (i', j₀) 1 ≠ m₀ := fun h ↦
        absurd (congrArg (· (i, j₀)) h) (by simp [m₀, hne.symm])
      simp [hne']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact hx (Subtype.ext (funext (Fin.addCases hx_cast hx_nat)))

/-- For `1 ∈ R` and `R ≤ Rat.addSubgroupInvPrimes {q | q ≠ p}`, every non-zero element of
`ratScaleSubgroup R (FuchsMatrixGroup p r s π)` has Baer type equal to `baerType R ⟨1, hR1⟩`
when `0 < s` and `π` is algebraically independent over `ℚ`. -/
theorem baerType_ratScale_fuchsMatrixGroup_eq (p : ℕ) [hp : Fact p.Prime]
    {R : AddSubgroup ℚ} (hR1 : (1 : ℚ) ∈ R)
    (hRp : R ≤ Rat.addSubgroupInvPrimes {q : ℕ | q ≠ p})
    {r s : ℕ} (hs : 0 < s) (π : Fin r → Fin s → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (fun k : Fin r × Fin s ↦ (π k.1 k.2 : ℚ_[p])))
    {x : ratScaleSubgroup R (FuchsMatrixGroup p r s π)} (hx : x ≠ 0) :
    baerType (ratScaleSubgroup R (FuchsMatrixGroup p r s π)) x = baerType R ⟨1, hR1⟩ := by
  let RG := ratScaleSubgroup R (FuchsMatrixGroup p r s π)
  obtain ⟨r₀, hr₀, g₀, hg₀, hxeq⟩ := (mem_ratScaleSubgroup_iff R _ x.1).mp x.2
  have hle : baerType R ⟨1, hR1⟩ ≤ baerType RG x := by
    have hr₀0 : (⟨r₀, hr₀⟩ : R) ≠ 0 := fun h0 ↦ hx (by
      have h0' : r₀ = 0 := congrArg Subtype.val h0
      ext k; simp [hxeq, h0'])
    let φ : R →+ RG :=
      { toFun := fun r ↦ ⟨(r : ℚ) • g₀, smul_mem_ratScaleSubgroup r.2 hg₀⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b ↦ Subtype.ext (by simp [add_smul]) }
    rw [← baerType_eq_baerType_one_of_addSubgroup_rat hR1 hr₀0,
      ← (show φ ⟨r₀, hr₀⟩ = x from Subtype.ext hxeq.symm)]
    exact baerType_le_map φ ⟨r₀, hr₀⟩
  have hge : baerType RG x ≤ baerType R ⟨1, hR1⟩ := by
    obtain ⟨m, hm0⟩ : ∃ m : Fin (r + s), x.1 m ≠ 0 := by
      by_contra hno; push Not at hno; exact hx (Subtype.ext (funext hno))
    let N_x : ℤ := (x.1 m).num
    let D_x : ℕ := (x.1 m).den
    have hNx0 : N_x ≠ 0 := Rat.num_ne_zero.mpr hm0
    have hdiv_bound : ∀ (q : Nat.Primes) (k : ℕ), q.1 ≠ p → (k : ℕ∞) ≤ pHeight RG q.1 x →
        ∀ t : ℕ, (q.1 ^ t : ℤ) ∣ N_x → ¬ ((q.1 ^ (t + 1) : ℤ) ∣ N_x) →
        t ≤ k → ((k - t : ℕ) : ℕ∞) ≤ pHeight R q.1 ⟨1, hR1⟩ := by
      intro q k hqp hk t ⟨N_x', hNx'⟩ hnt_dvd htk
      rw [coe_le_pHeight_iff] at hk ⊢
      obtain ⟨y, hy⟩ := hk
      obtain ⟨r₁, hr₁, g₁, hg₁, hy_eq⟩ := (mem_ratScaleSubgroup_iff R _ y.1).mp y.2
      obtain ⟨a₁, n₁, hg1_eq⟩ := (Rat.mem_addSubgroupInvPrime_iff_exists_div_pow hp.1).mp
        (((mem_fuchsMatrixGroup_iff p π g₁).mp hg₁).1 m)
      have hmul_q : (q.1 ^ k : ℚ) * (r₁ * ((a₁ : ℚ) / (p : ℚ) ^ n₁)) = x.1 m := by
        have hy' := congrFun (congrArg Subtype.val hy) m
        simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow] at hy'
        rw [← hy', hy_eq, Pi.smul_apply, smul_eq_mul, hg1_eq]
      have hq_ndvd : ¬ ((q.1 : ℤ) ∣ N_x') := fun ⟨w, hw⟩ ↦
        hnt_dvd ⟨w, by rw [hNx', hw, pow_succ]; ring⟩
      have hq_pow_eq : (q.1 ^ (k - t) : ℚ) * (((D_x : ℤ) * a₁) • r₁) =
          ((p ^ n₁ : ℤ) * N_x' : ℤ) := by
        have hqt0 : (q.1 : ℚ) ^ t ≠ 0 := pow_ne_zero t (Nat.cast_ne_zero.mpr q.2.ne_zero)
        have hpn0 : (p : ℚ) ^ n₁ ≠ 0 := pow_ne_zero n₁ (Nat.cast_ne_zero.mpr hp.1.ne_zero)
        have hmul_D : (q.1 ^ k : ℚ) * (((D_x : ℤ) * a₁) • r₁) = (p : ℚ) ^ n₁ * (N_x : ℚ) := by
          calc (q.1 ^ k : ℚ) * (((D_x : ℤ) * a₁) • r₁)
              = (D_x : ℚ) * (p : ℚ) ^ n₁ * ((q.1 ^ k : ℚ) * (r₁ * ((a₁ : ℚ) / (p : ℚ) ^ n₁))) := by
                  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; field_simp [hpn0]
            _ = (p : ℚ) ^ n₁ * (x.1 m * (D_x : ℚ)) := by rw [hmul_q]; ring
            _ = (p : ℚ) ^ n₁ * (N_x : ℚ) := by rw [rat_mul_den']
        rw [show (q.1 : ℚ) ^ k = (q.1 : ℚ) ^ t * (q.1 : ℚ) ^ (k - t) by
          rw [← pow_add, Nat.add_sub_of_le htk], mul_assoc,
          show (N_x : ℚ) = (q.1 : ℚ) ^ t * (N_x' : ℚ) by exact_mod_cast hNx'] at hmul_D
        have hcancel := mul_left_cancel₀ hqt0 (hmul_D.trans
          (show (p : ℚ) ^ n₁ * ((q.1 : ℚ) ^ t * (N_x' : ℚ)) =
            (q.1 : ℚ) ^ t * ((p : ℚ) ^ n₁ * (N_x' : ℚ)) by ring))
        push_cast; exact hcancel
      let s₁ : R := ((D_x : ℤ) * a₁) • ⟨r₁, hr₁⟩
      have hcop : IsCoprime ((p ^ n₁ : ℤ) * N_x') ((q.1 ^ (k - t) : ℕ) : ℤ) := by
        have h1 : IsCoprime (p ^ n₁ : ℤ) ((q.1 ^ (k - t) : ℕ) : ℤ) := by
          exact_mod_cast (((Nat.coprime_primes hp.1 q.2).mpr hqp.symm).pow n₁ (k - t)).isCoprime
        have h2 : IsCoprime N_x' ((q.1 ^ (k - t) : ℕ) : ℤ) := by
          have hq_cop : Nat.Coprime N_x'.natAbs (q.1 ^ (k - t)) :=
            (q.2.coprime_iff_not_dvd.mpr fun hd ↦ hq_ndvd (Int.natCast_dvd.mpr hd)).symm.pow_right _
          rcases Int.natAbs_eq N_x' with hpos | hneg
          · rw [hpos]; exact_mod_cast hq_cop.isCoprime
          · rw [hneg]; exact_mod_cast hq_cop.isCoprime.neg_left
        exact h1.mul_left h2
      rcases hcop with ⟨α, β, hab⟩
      refine ⟨α • s₁ + β • ⟨1, hR1⟩, Subtype.ext ?_⟩
      simp only [AddSubgroup.coe_nsmul, nsmul_eq_mul, Nat.cast_pow, AddSubgroup.coe_add,
        AddSubgroup.coe_zsmul, zsmul_eq_mul, mul_one]
      calc (q.1 : ℚ) ^ (k - t) * ((α : ℚ) * (s₁ : ℚ) + (β : ℚ))
          = (α : ℚ) * ((q.1 : ℚ) ^ (k - t) * (s₁ : ℚ)) + (β : ℚ) * ((q.1 ^ (k - t) : ℕ) : ℤ) := by
              push_cast; ring
        _ = ((α * ((p ^ n₁ : ℤ) * N_x') + β * ((q.1 ^ (k - t) : ℕ) : ℤ) : ℤ) : ℚ) := by
              rw [show (s₁ : ℚ) = (((D_x : ℤ) * a₁) • r₁) by simp [s₁, zsmul_eq_mul], hq_pow_eq]
              push_cast; rfl
        _ = 1 := by rw [hab, Int.cast_one]
    change CharacteristicLe (characteristicSeq RG x) (characteristicSeq R ⟨1, hR1⟩)
    refine ⟨?_, fun q htop ↦ ?_⟩
    · refine (((Set.finite_singleton p).preimage fun _ _ _ _ h ↦ Subtype.ext h).union
        (N_x.natAbs.primeFactors.finite_toSet.preimage fun _ _ _ _ h ↦ Subtype.ext h)).subset
        fun q hq ↦ ?_
      simp only [not_le] at hq
      by_contra hnotS
      have hqp : q.1 ≠ p := fun h ↦ hnotS (Or.inl h)
      have hq_int_ndvd : ¬ ((q.1 : ℤ) ∣ N_x) := fun hd ↦
        hnotS (Or.inr (Nat.mem_primeFactors.mpr ⟨q.2, Int.natCast_dvd.mp hd,
          Int.natAbs_ne_zero.mpr hNx0⟩))
      have hle_q : pHeight RG q.1 x ≤ pHeight R q.1 ⟨1, hR1⟩ := by
        by_cases htop : pHeight RG q.1 x = ⊤
        · rw [htop, top_le_iff, pHeight_eq_top_iff]
          intro k
          simpa [coe_le_pHeight_iff] using
            hdiv_bound q k hqp (htop ▸ le_top) 0 (by simp)
              (by simpa using hq_int_ndvd) (Nat.zero_le k)
        · have hn := ENat.natCast_toNat htop
          rw [← hn]
          simpa using hdiv_bound q (pHeight RG q.1 x).toNat hqp hn.le 0 (by simp)
            (by simpa using hq_int_ndvd) (Nat.zero_le _)
      exact absurd hle_q (not_le_of_gt hq)
    · by_cases hqp : q.1 = p
      · rw [characteristicSeq_apply, hqp] at htop
        exact absurd htop (pHeight_ne_top_of_ratScale_fuchsMatrixGroup p hRp hs π hπ hx)
      · rw [characteristicSeq_apply, pHeight_eq_top_iff] at htop ⊢
        obtain ⟨t, htdvd, htndvd⟩ := exists_exact_prime_power_dvd q.2 hNx0
        intro k
        have hk_R := hdiv_bound q (k + t) hqp
          ((coe_le_pHeight_iff q.1 x (k + t)).mpr (htop (k + t))) t htdvd htndvd
          (Nat.le_add_left t k)
        rwa [Nat.add_sub_cancel, coe_le_pHeight_iff] at hk_R
  exact le_antisymm hge hle

/-- For `1 ∈ R` and `R ≤ Rat.addSubgroupInvPrimes {q | q ≠ p}`,
`ratScaleSubgroup R (FuchsMatrixGroup p r s π)` is homogeneous when `0 < s` and `π` is
algebraically independent over `ℚ`. -/
theorem isHomogeneous_ratScale_fuchsMatrixGroup (p : ℕ) [Fact p.Prime]
    {R : AddSubgroup ℚ} (hR1 : (1 : ℚ) ∈ R)
    (hRp : R ≤ Rat.addSubgroupInvPrimes {q : ℕ | q ≠ p})
    {r s : ℕ} (hs : 0 < s) (π : Fin r → Fin s → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (fun k : Fin r × Fin s ↦ (π k.1 k.2 : ℚ_[p]))) :
    IsHomogeneous (ratScaleSubgroup R (FuchsMatrixGroup p r s π)) := by
  have hnt : Nontrivial (ratScaleSubgroup R (FuchsMatrixGroup p r s π)) :=
    ⟨⟨⟨stdBasis (r + s) ⟨r, Nat.lt_add_of_pos_right hs⟩,
      le_ratScaleSubgroup_of_one_mem hR1 _ (stdBasis_mem_fuchsMatrixGroup p π _)⟩, 0, fun h0 ↦ by
        have := congrFun (congrArg Subtype.val h0) ⟨r, Nat.lt_add_of_pos_right hs⟩
        simp at this⟩⟩
  refine ⟨hnt, inferInstance, fun a b ha hb ↦ ?_⟩
  rw [baerType_ratScale_fuchsMatrixGroup_eq p hR1 hRp hs π hπ ha,
    baerType_ratScale_fuchsMatrixGroup_eq p hR1 hRp hs π hπ hb]

/-- Every non-zero element of `FuchsMatrixGroup p r s π` has zero Baer type `[(0, 0, ...)]`
when `0 < s` and `π` is algebraically independent over `ℚ`. -/
theorem baerType_fuchsMatrixGroup_eq_zero (p : ℕ) [Fact p.Prime] {r s : ℕ} (hs : 0 < s)
    (π : Fin r → Fin s → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (fun k : Fin r × Fin s ↦ (π k.1 k.2 : ℚ_[p])))
    {x : FuchsMatrixGroup p r s π} (hx : x ≠ 0) :
    baerType (FuchsMatrixGroup p r s π) x = Quotient.mk characteristicSetoid (fun _ ↦ 0) := by
  have h1 : (1 : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ) := AddSubgroup.mem_zmultiples 1
  have hRp : AddSubgroup.zmultiples (1 : ℚ) ≤ Rat.addSubgroupInvPrimes {q : ℕ | q ≠ p} := by
    rintro q hq l _ hdiv
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    simp only [zsmul_eq_mul, mul_one, Rat.den_intCast, Nat.dvd_one] at hdiv
    exact absurd hdiv ‹l.Prime›.ne_one
  let R := AddSubgroup.zmultiples (1 : ℚ)
  let RG := ratScaleSubgroup R (FuchsMatrixGroup p r s π)
  have hmem : ∀ y, y ∈ FuchsMatrixGroup p r s π ↔ y ∈ RG := fun y ↦ by
    rw [← ratScaleSubgroup_zmultiples_one (FuchsMatrixGroup p r s π)]
  let e : FuchsMatrixGroup p r s π ≃+ RG :=
    { toFun := fun g ↦ ⟨g.1, (hmem g.1).mp g.2⟩
      invFun := fun y ↦ ⟨y.1, (hmem y.1).mpr y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hex_ne : e x ≠ 0 := fun h ↦ hx (e.injective (h.trans (map_zero e).symm))
  have hbaer_R : baerType R ⟨1, h1⟩ = Quotient.mk characteristicSetoid (fun _ ↦ 0) := by
    apply Quotient.sound
    have hzero : ∀ q : Nat.Primes, pHeight R q.1 ⟨1, h1⟩ = 0 := fun q ↦ by
      rw [← nonpos_iff_eq_zero]; refine sSup_le fun n hn ↦ ?_; by_contra hlt
      obtain ⟨y, hy⟩ := hn 1 (Order.one_le_iff_ne_zero.mpr fun h0 ↦ hlt (h0 ▸ le_rfl))
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp y.2
      have hmul : (q.1 : ℤ) * m = 1 := by
        have hy1 := congrArg Subtype.val hy
        simp only [AddSubgroup.coe_nsmul, nsmul_eq_mul, pow_one, ← hm, zsmul_eq_mul,
          mul_one] at hy1
        exact_mod_cast hy1
      exact q.2.ne_one (Int.ofNat.inj
        (Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg q.1) hmul))
    refine ⟨?_, ?_⟩ <;> simp [characteristicSeq_apply, hzero]
  rw [← baerType_map_addEquiv e x,
    baerType_ratScale_fuchsMatrixGroup_eq p h1 hRp hs π hπ hex_ne, hbaer_R]

/-- `FuchsMatrixGroup p r s π` is homogeneous of zero type when `0 < s` and `π` is
algebraically independent over `ℚ`. -/
theorem isHomogeneous_fuchsMatrixGroup (p : ℕ) [Fact p.Prime] {r s : ℕ} (hs : 0 < s)
    (π : Fin r → Fin s → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (fun k : Fin r × Fin s ↦ (π k.1 k.2 : ℚ_[p]))) :
    IsHomogeneous (FuchsMatrixGroup p r s π) := by
  refine ⟨⟨⟨stdBasis (r + s) ⟨r, Nat.lt_add_of_pos_right hs⟩,
    stdBasis_mem_fuchsMatrixGroup p π _⟩, 0, fun h ↦ by
      have := congrFun (congrArg Subtype.val h) ⟨r, Nat.lt_add_of_pos_right hs⟩
      simp at this⟩, inferInstance, fun a b ha hb ↦ ?_⟩
  rw [baerType_fuchsMatrixGroup_eq_zero p hs π hπ ha,
    baerType_fuchsMatrixGroup_eq_zero p hs π hπ hb]

end RankAndHomogeneity

section HomAndEndRigidity

private lemma matrix_eq_of_stdBasis_mem {n₁ n₂ : ℕ} {S₁ : AddSubgroup (Fin n₁ → ℚ)}
    (hS₁ : ∀ k : Fin n₁, stdBasis n₁ k ∈ S₁) {S₂ : AddSubgroup (Fin n₂ → ℚ)}
    (φ : S₁ →+ S₂) (x : S₁) (m : Fin n₂) :
    (φ x).1 m = ∑ k : Fin n₁, x.1 k * (φ ⟨stdBasis n₁ k, hS₁ k⟩).1 m := by
  obtain ⟨D, hD_pos, c, hx_mul, hrat⟩ := exists_denom_clearing_stdBasis hS₁ x
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hφ_mul := congrFun (congrArg Subtype.val (map_zsmul φ (D : ℤ) x)) m
  rw [hx_mul, map_sum] at hφ_mul
  have hcoe_φ :
      ((∑ k : Fin n₁, φ (c k • (⟨stdBasis n₁ k, hS₁ k⟩ : S₁)) : S₂) : Fin n₂ → ℚ) =
        ∑ k : Fin n₁, (c k : ℚ) • (φ ⟨stdBasis n₁ k, hS₁ k⟩).1 := by
    rw [← S₂.coe_subtype, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_zsmul]; simp [Int.cast_smul_eq_zsmul]
  rw [AddSubgroup.coe_zsmul, hcoe_φ, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
    Finset.sum_apply] at hφ_mul
  calc (φ x).1 m = ((D : ℚ) * (φ x).1 m) / (D : ℚ) := (mul_div_cancel_left₀ _ hDq).symm
    _ = (∑ k : Fin n₁, (c k : ℚ) * (φ ⟨stdBasis n₁ k, hS₁ k⟩).1 m) / (D : ℚ) := by
        rw [← hφ_mul]; simp [Pi.smul_apply, smul_eq_mul]
    _ = ∑ k : Fin n₁, x.1 k * (φ ⟨stdBasis n₁ k, hS₁ k⟩).1 m := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← hrat k]; ring

private lemma fuchs_hom_quadratic_identity (p : ℕ) [hp : Fact p.Prime] {r₁ s₁ r₂ s₂ : ℕ}
    (π₁ : Fin r₁ → Fin s₁ → ℤ_[p]) (π₂ : Fin r₂ → Fin s₂ → ℤ_[p])
    {S₁ : AddSubgroup (Fin (r₁ + s₁) → ℚ)} (hS₁ : FuchsMatrixGroup p r₁ s₁ π₁ ≤ S₁)
    {S₂ : AddSubgroup (Fin (r₂ + s₂) → ℚ)}
    (hS₂ : ∀ y ∈ S₂, ∀ j : Fin s₂,
      ‖(y (Fin.natAdd r₂ j) : ℚ_[p]) -
        ∑ i : Fin r₂, (y (Fin.castAdd s₂ i) : ℚ_[p]) * (π₂ i j : ℚ_[p])‖ ≤ 1)
    (φ : S₁ →+ S₂) (i₁ : Fin r₁) (j₂ : Fin s₂) :
    let A : Fin (r₁ + s₁) → Fin (r₂ + s₂) → ℚ :=
      fun k m ↦ (φ ⟨stdBasis (r₁ + s₁) k, hS₁ (stdBasis_mem_fuchsMatrixGroup p π₁ k)⟩).1 m
    (A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) +
      ∑ j₁ : Fin s₁, (π₁ i₁ j₁ : ℚ_[p]) * (A (Fin.natAdd r₁ j₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) -
      ∑ i₂ : Fin r₂, ((A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂) : ℚ_[p]) +
        ∑ j₁ : Fin s₁, (π₁ i₁ j₁ : ℚ_[p]) *
          (A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂) : ℚ_[p])) * (π₂ i₂ j₂ : ℚ_[p]) = 0 := by
  intro A
  have hstd : ∀ k : Fin (r₁ + s₁), stdBasis (r₁ + s₁) k ∈ S₁ :=
    fun k ↦ hS₁ (stdBasis_mem_fuchsMatrixGroup p π₁ k)
  let E : ℚ_[p] := (A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) +
      ∑ j₁ : Fin s₁, (π₁ i₁ j₁ : ℚ_[p]) * (A (Fin.natAdd r₁ j₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) -
      ∑ i₂ : Fin r₂, ((A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂) : ℚ_[p]) +
        ∑ j₁ : Fin s₁, (π₁ i₁ j₁ : ℚ_[p]) *
          (A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂) : ℚ_[p])) * (π₂ i₂ j₂ : ℚ_[p])
  by_contra hE0
  obtain ⟨K, hK⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hE0)
  let C : Fin s₁ → ℚ_[p] := fun j₁ ↦
    (A (Fin.natAdd r₁ j₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) -
      ∑ i₂ : Fin r₂, (A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂) : ℚ_[p]) * (π₂ i₂ j₂ : ℚ_[p])
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.one_lt
  choose Mj hMj using fun j₁ : Fin s₁ ↦ pow_unbounded_of_one_lt ‖C j₁‖ hp_gt
  let M : ℕ := Finset.univ.sup Mj
  let n : ℕ := K + M
  let x_n : S₁ := ⟨fuchsApprox p π₁ i₁ n, hS₁ (fuchsApprox_mem_fuchsMatrixGroup p π₁ i₁ n)⟩
  let y := (φ x_n).1
  have hy_coe : ∀ m : Fin (r₂ + s₂), (p : ℚ_[p]) ^ n * (y m : ℚ_[p]) =
      (A (Fin.castAdd s₁ i₁) m : ℚ_[p]) +
        ∑ j₁ : Fin s₁, ((((π₁ i₁ j₁).toZModPow n).val : ℚ) : ℚ_[p]) *
          (A (Fin.natAdd r₁ j₁) m : ℚ_[p]) := fun m ↦ by
    have hpn0 : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.1.ne_zero)
    have hmat := matrix_eq_of_stdBasis_mem hstd φ x_n m
    change y m = ∑ k : Fin (r₁ + s₁), fuchsApprox p π₁ i₁ n k * A k m at hmat
    have htop : (∑ i' : Fin r₁, fuchsApprox p π₁ i₁ n (Fin.castAdd s₁ i') *
        A (Fin.castAdd s₁ i') m) = ((p : ℚ) ^ n)⁻¹ * A (Fin.castAdd s₁ i₁) m := by
      rw [Finset.sum_eq_single i₁]
      · simp [inv_pow]
      · intro i' _ hne; simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    have hq : (p : ℚ) ^ n * y m = A (Fin.castAdd s₁ i₁) m +
        ∑ j₁ : Fin s₁, (((π₁ i₁ j₁).toZModPow n).val : ℚ) * A (Fin.natAdd r₁ j₁) m := by
      rw [hmat, Fin.sum_univ_add, htop, mul_add, ← mul_assoc, mul_inv_cancel₀ hpn0, one_mul,
        Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j₁ _ ↦ by
        rw [fuchsApprox_natAdd]; field_simp [hpn0])
    simpa using congrArg (Rat.cast : ℚ → ℚ_[p]) hq
  let E_n : ℚ_[p] := (p : ℚ_[p]) ^ n * ((y (Fin.natAdd r₂ j₂) : ℚ_[p]) -
    ∑ i₂ : Fin r₂, (y (Fin.castAdd s₂ i₂) : ℚ_[p]) * (π₂ i₂ j₂ : ℚ_[p]))
  have hEn_val : E_n = (A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) +
      ∑ j₁ : Fin s₁, ((((π₁ i₁ j₁).toZModPow n).val : ℚ) : ℚ_[p]) *
        (A (Fin.natAdd r₁ j₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) -
      ∑ i₂ : Fin r₂, ((A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂) : ℚ_[p]) +
        ∑ j₁ : Fin s₁, ((((π₁ i₁ j₁).toZModPow n).val : ℚ) : ℚ_[p]) *
          (A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂) : ℚ_[p])) * (π₂ i₂ j₂ : ℚ_[p]) := by
    simp only [E_n, mul_sub, hy_coe, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i₂ _ ↦ by rw [← hy_coe (Fin.castAdd s₂ i₂)]; ring
  have hEn_le : ‖E_n‖ ≤ (p : ℝ) ^ (-K : ℤ) := by
    have hnorm_En : ‖E_n‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
      rw [show E_n = _ from rfl, norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast,
        ← zpow_neg]
      exact mul_le_of_le_one_right (zpow_nonneg (by positivity) _) (hS₂ y (φ x_n).2 j₂)
    exact hnorm_En.trans (zpow_le_zpow_right₀ hp_gt.le (by omega))
  have hreorg : ∀ f : Fin s₁ → ℚ_[p],
      ((A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) +
        ∑ j₁ : Fin s₁, f j₁ * (A (Fin.natAdd r₁ j₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) -
        ∑ i₂ : Fin r₂, ((A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂) : ℚ_[p]) +
          ∑ j₁ : Fin s₁, f j₁ * (A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂) : ℚ_[p])) *
          (π₂ i₂ j₂ : ℚ_[p])) =
      (A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) -
        (∑ i₂ : Fin r₂, (A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂) : ℚ_[p]) *
          (π₂ i₂ j₂ : ℚ_[p])) + ∑ j₁ : Fin s₁, f j₁ * C j₁ := fun f ↦ by
    have hcomm : (∑ i₂ : Fin r₂, (∑ j₁ : Fin s₁, f j₁ *
          (A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂) : ℚ_[p])) * (π₂ i₂ j₂ : ℚ_[p])) =
        ∑ j₁ : Fin s₁, f j₁ * ∑ i₂ : Fin r₂,
          (A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂) : ℚ_[p]) * (π₂ i₂ j₂ : ℚ_[p]) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j₁ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
    simp only [add_mul, Finset.sum_add_distrib, hcomm, C, mul_sub, Finset.sum_sub_distrib]; abel
  have hE_eq : E = (A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) -
      (∑ i₂ : Fin r₂, (A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂) : ℚ_[p]) *
        (π₂ i₂ j₂ : ℚ_[p])) + ∑ j₁ : Fin s₁, (π₁ i₁ j₁ : ℚ_[p]) * C j₁ :=
    hreorg fun j₁ ↦ (π₁ i₁ j₁ : ℚ_[p])
  have hEn_eq : E_n = (A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) -
      (∑ i₂ : Fin r₂, (A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂) : ℚ_[p]) *
        (π₂ i₂ j₂ : ℚ_[p])) +
      ∑ j₁ : Fin s₁, ((((π₁ i₁ j₁).toZModPow n).val : ℚ) : ℚ_[p]) * C j₁ :=
    hEn_val.trans (hreorg fun j₁ ↦ ((((π₁ i₁ j₁).toZModPow n).val : ℚ) : ℚ_[p]))
  have hdiff_eq : E - E_n =
      ∑ j₁ : Fin s₁, ((π₁ i₁ j₁ : ℚ_[p]) - ((((π₁ i₁ j₁).toZModPow n).val : ℚ) : ℚ_[p])) *
        C j₁ := by
    rw [hE_eq, hEn_eq]
    simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_mul]
  have hdiff_le : ‖E - E_n‖ ≤ (p : ℝ) ^ (-K : ℤ) := by
    rw [hdiff_eq]
    refine padic_norm_sum_le Finset.univ _ (zpow_nonneg (by positivity) _) fun j₁ _ ↦ ?_
    rw [norm_mul]
    have h2 : ‖C j₁‖ ≤ (p : ℝ) ^ (M : ℤ) := by
      exact_mod_cast (hMj j₁).le.trans
        (pow_le_pow_right₀ hp_gt.le (Finset.le_sup (Finset.mem_univ j₁)))
    calc ‖(π₁ i₁ j₁ : ℚ_[p]) - ((((π₁ i₁ j₁).toZModPow n).val : ℚ) : ℚ_[p])‖ * ‖C j₁‖
        ≤ (p : ℝ) ^ (-n : ℤ) * (p : ℝ) ^ (M : ℤ) :=
          mul_le_mul (padicInt_sub_toZModPow_norm (π₁ i₁ j₁) n) h2 (norm_nonneg _)
            (zpow_nonneg (by positivity) _)
      _ = (p : ℝ) ^ (-K : ℤ) := by
          rw [← zpow_add₀ (by positivity : (p : ℝ) ≠ 0)]; congr 1; dsimp [n]; omega
  have hE_le : ‖E‖ ≤ (p : ℝ) ^ (-K : ℤ) := by
    rw [show E = E_n + (E - E_n) by ring]
    exact (Padic.nonarchimedean _ _).trans (max_le hEn_le hdiff_le)
  exact not_lt_of_ge hE_le hK

private lemma hom_eq_zero_of_quadratic_identity (p : ℕ) [Fact p.Prime] {r₁ s₁ r₂ s₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hs₂ : 1 ≤ s₂)
    (π₁ : Fin r₁ → Fin s₁ → ℤ_[p]) (π₂ : Fin r₂ → Fin s₂ → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (Sum.elim
      (fun k : Fin r₁ × Fin s₁ ↦ (π₁ k.1 k.2 : ℚ_[p]))
      (fun k : Fin r₂ × Fin s₂ ↦ (π₂ k.1 k.2 : ℚ_[p]))))
    {S₁ : AddSubgroup (Fin (r₁ + s₁) → ℚ)} (hS₁ : ∀ k : Fin (r₁ + s₁), stdBasis (r₁ + s₁) k ∈ S₁)
    {S₂ : AddSubgroup (Fin (r₂ + s₂) → ℚ)} (φ : S₁ →+ S₂)
    (hid : ∀ (i₁ : Fin r₁) (j₂ : Fin s₂),
      let A : Fin (r₁ + s₁) → Fin (r₂ + s₂) → ℚ :=
        fun k m ↦ (φ ⟨stdBasis (r₁ + s₁) k, hS₁ k⟩).1 m
      (A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) +
        ∑ j₁ : Fin s₁, (π₁ i₁ j₁ : ℚ_[p]) * (A (Fin.natAdd r₁ j₁) (Fin.natAdd r₂ j₂) : ℚ_[p]) -
        ∑ i₂ : Fin r₂, ((A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂) : ℚ_[p]) +
          ∑ j₁ : Fin s₁, (π₁ i₁ j₁ : ℚ_[p]) *
            (A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂) : ℚ_[p])) * (π₂ i₂ j₂ : ℚ_[p]) = 0) :
    φ = 0 := by
  classical
  let A : Fin (r₁ + s₁) → Fin (r₂ + s₂) → ℚ :=
    fun k m ↦ (φ ⟨stdBasis (r₁ + s₁) k, hS₁ k⟩).1 m
  let ι := (Fin r₁ × Fin s₁) ⊕ (Fin r₂ × Fin s₂)
  have hCX : ∀ (c : ℚ) (a : ι),
      MvPolynomial.C c * MvPolynomial.X a = MvPolynomial.monomial (Finsupp.single a 1) c :=
    fun c a ↦ by
      rw [show (MvPolynomial.X a : MvPolynomial ι ℚ) = MvPolynomial.monomial (Finsupp.single a 1) 1
        from rfl, MvPolynomial.C_mul_monomial, mul_one]
  have hMX : ∀ (c : ℚ) (a b : ι),
      MvPolynomial.monomial (Finsupp.single a 1) c * MvPolynomial.X b =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) c :=
    fun c a b ↦ by
      rw [show (MvPolynomial.X b : MvPolynomial ι ℚ) = MvPolynomial.monomial (Finsupp.single b 1) 1
        from rfl, MvPolynomial.monomial_mul_monomial, mul_one]
  have hP : ∀ (i₁ : Fin r₁) (j₂ : Fin s₂),
      MvPolynomial.monomial (0 : ι →₀ ℕ) (A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂)) +
        (∑ j₁ : Fin s₁, MvPolynomial.monomial (Finsupp.single (Sum.inl (i₁, j₁)) 1)
          (A (Fin.natAdd r₁ j₁) (Fin.natAdd r₂ j₂))) -
        (∑ i₂ : Fin r₂, MvPolynomial.monomial (Finsupp.single (Sum.inr (i₂, j₂)) 1)
          (A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂))) -
        (∑ i₂ : Fin r₂, ∑ j₁ : Fin s₁, MvPolynomial.monomial
          (Finsupp.single (Sum.inl (i₁, j₁)) 1 + Finsupp.single (Sum.inr (i₂, j₂)) 1)
          (A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂))) = 0 := fun i₁ j₂ ↦ by
    have h0 : (MvPolynomial.C (A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂)) +
        (∑ j₁ : Fin s₁, MvPolynomial.C (A (Fin.natAdd r₁ j₁) (Fin.natAdd r₂ j₂)) *
          MvPolynomial.X (Sum.inl (i₁, j₁))) -
        (∑ i₂ : Fin r₂, (MvPolynomial.C (A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂)) +
          ∑ j₁ : Fin s₁, MvPolynomial.C (A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂)) *
            MvPolynomial.X (Sum.inl (i₁, j₁))) * MvPolynomial.X (Sum.inr (i₂, j₂))) :
          MvPolynomial ι ℚ) = 0 := by
      apply algebraicIndependent_iff_injective_aeval.mp hπ; rw [map_zero]
      simp only [map_sub, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        eq_ratCast, Sum.elim_inl, Sum.elim_inr]
      have hm : ∀ (j₁ : Fin s₁) (c : ℚ_[p]),
          (π₁ i₁ j₁ : ℚ_[p]) * c = c * (π₁ i₁ j₁ : ℚ_[p]) := fun _ _ ↦ mul_comm _ _
      simpa only [hm] using hid i₁ j₂
    simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib, sub_add_eq_sub_sub, hCX, hMX] at h0
    rw [MvPolynomial.C_apply] at h0; exact h0
  let deg : (ι →₀ ℕ) → ℕ := fun m ↦ ∑ x : ι, m x
  have hdeg0 : deg 0 = 0 := by simp [deg]
  have hdeg1 : ∀ a : ι, deg (Finsupp.single a 1) = 1 := fun a ↦ by simp [deg]
  have hdeg2 : ∀ a b : ι, deg (Finsupp.single a 1 + Finsupp.single b 1) = 2 := fun a b ↦ by
    simp [deg, Finset.sum_add_distrib]
  have hT12 : ∀ i₁ j₂, A (Fin.castAdd s₁ i₁) (Fin.natAdd r₂ j₂) = 0 := fun i₁ j₂ ↦ by
    have hc := congrArg (MvPolynomial.lcoeff ℚ 0) (hP i₁ j₂)
    have hne1 : ∀ a : ι, Finsupp.single a 1 ≠ (0 : ι →₀ ℕ) := fun a h ↦ by
      have := congrArg deg h; rw [hdeg1, hdeg0] at this; omega
    have hne2 : ∀ a b : ι, Finsupp.single a 1 + Finsupp.single b 1 ≠ (0 : ι →₀ ℕ) := fun a b h ↦ by
      have := congrArg deg h; rw [hdeg2, hdeg0] at this; omega
    simpa [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, hne1, hne2] using hc
  have hT22 : ∀ j₁ j₂, A (Fin.natAdd r₁ j₁) (Fin.natAdd r₂ j₂) = 0 := fun j₁ j₂ ↦ by
    let i₁ : Fin r₁ := ⟨0, hr₁⟩
    let m₀ : ι →₀ ℕ := Finsupp.single (Sum.inl (i₁, j₁)) 1
    have hc := congrArg (MvPolynomial.lcoeff ℚ m₀) (hP i₁ j₂)
    have h0 : (0 : ι →₀ ℕ) ≠ m₀ := fun h ↦ by
      have := congrArg deg h; rw [hdeg0, hdeg1] at this; omega
    have h2 : ∀ i₂ : Fin r₂, Finsupp.single (Sum.inr (i₂, j₂)) 1 ≠ m₀ := fun i₂ h ↦ by
      have := congrArg (· (Sum.inl (i₁, j₁))) h; simp [m₀] at this
    have h3 : ∀ a b : ι, Finsupp.single a 1 + Finsupp.single b 1 ≠ m₀ := fun a b h ↦ by
      have := congrArg deg h; rw [hdeg2, hdeg1] at this; omega
    simp only [map_sub, map_add, map_sum, map_zero, MvPolynomial.lcoeff_apply,
      MvPolynomial.coeff_monomial, h0, ↓reduceIte, h2, h3, Finset.sum_const_zero,
      zero_add, sub_zero] at hc
    rw [Finset.sum_eq_single j₁] at hc
    · simpa [m₀] using hc
    · intro j₁' _ hne; rw [ite_eq_right_iff]; intro h
      exact absurd (congrArg (· (Sum.inl (i₁, j₁'))) h) (by simp [m₀, hne.symm])
    · intro hj; exact absurd (Finset.mem_univ j₁) hj
  have hT11 : ∀ i₁ i₂, A (Fin.castAdd s₁ i₁) (Fin.castAdd s₂ i₂) = 0 := fun i₁ i₂ ↦ by
    let j₂ : Fin s₂ := ⟨0, hs₂⟩
    let m₀ : ι →₀ ℕ := Finsupp.single (Sum.inr (i₂, j₂)) 1
    have hc := congrArg (MvPolynomial.lcoeff ℚ m₀) (hP i₁ j₂)
    have h0 : (0 : ι →₀ ℕ) ≠ m₀ := fun h ↦ by
      have := congrArg deg h; rw [hdeg0, hdeg1] at this; omega
    have h1 : ∀ j₁ : Fin s₁, Finsupp.single (Sum.inl (i₁, j₁)) 1 ≠ m₀ := fun j₁ h ↦ by
      have := congrArg (· (Sum.inr (i₂, j₂))) h; simp [m₀] at this
    have h3 : ∀ a b : ι, Finsupp.single a 1 + Finsupp.single b 1 ≠ m₀ := fun a b h ↦ by
      have := congrArg deg h; rw [hdeg2, hdeg1] at this; omega
    simp only [map_sub, map_add, map_sum, map_zero, MvPolynomial.lcoeff_apply,
      MvPolynomial.coeff_monomial, h0, ↓reduceIte, h1, h3, Finset.sum_const_zero,
      add_zero, zero_sub, sub_zero, neg_eq_zero] at hc
    rw [Finset.sum_eq_single i₂] at hc
    · simpa [m₀] using hc
    · intro i₂' _ hne; rw [ite_eq_right_iff]; intro h
      exact absurd (congrArg (· (Sum.inr (i₂', j₂))) h) (by simp [m₀, hne.symm])
    · intro hi; exact absurd (Finset.mem_univ i₂) hi
  have hT21 : ∀ j₁ i₂, A (Fin.natAdd r₁ j₁) (Fin.castAdd s₂ i₂) = 0 := fun j₁ i₂ ↦ by
    let i₁ : Fin r₁ := ⟨0, hr₁⟩
    let j₂ : Fin s₂ := ⟨0, hs₂⟩
    let m₀ : ι →₀ ℕ := Finsupp.single (Sum.inl (i₁, j₁)) 1 + Finsupp.single (Sum.inr (i₂, j₂)) 1
    have hc := congrArg (MvPolynomial.lcoeff ℚ m₀) (hP i₁ j₂)
    have h0 : (0 : ι →₀ ℕ) ≠ m₀ := fun h ↦ by
      have := congrArg deg h; rw [hdeg0, hdeg2] at this; omega
    have h1 : ∀ a : ι, Finsupp.single a 1 ≠ m₀ := fun a h ↦ by
      have := congrArg deg h; rw [hdeg1, hdeg2] at this; omega
    simp only [map_sub, map_add, map_sum, map_zero, MvPolynomial.lcoeff_apply,
      MvPolynomial.coeff_monomial, h0, ↓reduceIte, h1, Finset.sum_const_zero,
      add_zero, sub_zero, zero_sub, neg_eq_zero] at hc
    rw [Finset.sum_eq_single i₂] at hc
    · rw [Finset.sum_eq_single j₁] at hc
      · simpa [m₀] using hc
      · intro j₁' _ hne; rw [ite_eq_right_iff]; intro h
        exact absurd (congrArg (· (Sum.inl (i₁, j₁'))) h) (by simp [m₀, hne.symm])
      · intro hj; exact absurd (Finset.mem_univ j₁) hj
    · intro i₂' _ hne; refine Finset.sum_eq_zero fun j₁' _ ↦ ?_
      rw [ite_eq_right_iff]; intro h
      exact absurd (congrArg (· (Sum.inr (i₂', j₂))) h) (by simp [m₀, hne.symm])
    · intro hi; exact absurd (Finset.mem_univ i₂) hi
  have hA0 : ∀ k m, A k m = 0 := Fin.addCases (fun i₁ ↦ Fin.addCases (hT11 i₁) (hT12 i₁))
    (fun j₁ ↦ Fin.addCases (hT21 j₁) (hT22 j₁))
  ext x m; change (φ x).1 m = 0
  rw [matrix_eq_of_stdBasis_mem hS₁ φ x m]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [A, hA0 k m]

/-- Disjointness of `Hom` between localized Fuchs matrix groups associated to jointly
algebraically independent $p$-adic matrices $\pi_1, \pi_2$. -/
theorem hom_eq_zero_of_algebraicIndependent_ratScale (p : ℕ) [Fact p.Prime]
    {R : AddSubgroup ℚ} (hR1 : (1 : ℚ) ∈ R)
    (hRp : R ≤ Rat.addSubgroupInvPrimes {q : ℕ | q ≠ p})
    {r₁ s₁ r₂ s₂ : ℕ} (hr₁ : 1 ≤ r₁) (hs₂ : 1 ≤ s₂)
    (π₁ : Fin r₁ → Fin s₁ → ℤ_[p]) (π₂ : Fin r₂ → Fin s₂ → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (Sum.elim
      (fun k : Fin r₁ × Fin s₁ ↦ (π₁ k.1 k.2 : ℚ_[p]))
      (fun k : Fin r₂ × Fin s₂ ↦ (π₂ k.1 k.2 : ℚ_[p]))))
    (φ : ratScaleSubgroup R (FuchsMatrixGroup p r₁ s₁ π₁) →+
      ratScaleSubgroup R (FuchsMatrixGroup p r₂ s₂ π₂)) :
    φ = 0 :=
  hom_eq_zero_of_quadratic_identity p hr₁ hs₂ π₁ π₂ hπ
    (fun k ↦ le_ratScaleSubgroup_of_one_mem hR1 _ (stdBasis_mem_fuchsMatrixGroup p π₁ k)) φ
    (fuchs_hom_quadratic_identity p π₁ π₂ (le_ratScaleSubgroup_of_one_mem hR1 _)
      (fun _ hy ↦ padic_norm_le_one_of_mem_ratScale_fuchsMatrixGroup p hRp π₂ hy) φ)

/-- Disjointness of `Hom` between Fuchs matrix groups associated to jointly algebraically
independent $p$-adic matrices $\pi_1, \pi_2$. -/
theorem hom_eq_zero_of_algebraicIndependent (p : ℕ) [Fact p.Prime]
    {r₁ s₁ r₂ s₂ : ℕ} (hr₁ : 1 ≤ r₁) (hs₂ : 1 ≤ s₂)
    (π₁ : Fin r₁ → Fin s₁ → ℤ_[p]) (π₂ : Fin r₂ → Fin s₂ → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (Sum.elim
      (fun k : Fin r₁ × Fin s₁ ↦ (π₁ k.1 k.2 : ℚ_[p]))
      (fun k : Fin r₂ × Fin s₂ ↦ (π₂ k.1 k.2 : ℚ_[p]))))
    (φ : FuchsMatrixGroup p r₁ s₁ π₁ →+ FuchsMatrixGroup p r₂ s₂ π₂) :
    φ = 0 :=
  hom_eq_zero_of_quadratic_identity p hr₁ hs₂ π₁ π₂ hπ
    (stdBasis_mem_fuchsMatrixGroup p π₁) φ
    (fuchs_hom_quadratic_identity p π₁ π₂ le_rfl
      (fun _ hy ↦ ((mem_fuchsMatrixGroup_iff p π₂ _).mp hy).2) φ)

/-- Every endomorphism of `FuchsMatrixGroup p 1 s π` ($s \ge 1$) is multiplication by an
integer when the entries of $\pi$ are algebraically independent over $\mathbb{Q}$. -/
theorem end_eq_zsmul_fuchsMatrixGroup (p : ℕ) [hp : Fact p.Prime] {s : ℕ} (hs : 1 ≤ s)
    (π : Fin 1 → Fin s → ℤ_[p])
    (hπ : AlgebraicIndependent ℚ (fun k : Fin 1 × Fin s ↦ (π k.1 k.2 : ℚ_[p])))
    (φ : FuchsMatrixGroup p 1 s π →+ FuchsMatrixGroup p 1 s π) :
    ∃ k : ℤ, ∀ x : FuchsMatrixGroup p 1 s π, φ x = k • x := by
  classical
  let A : Fin (1 + s) → Fin (1 + s) → ℚ :=
    fun k m ↦ (φ ⟨stdBasis (1 + s) k, stdBasis_mem_fuchsMatrixGroup p π k⟩).1 m
  let κ : ℚ := A (Fin.castAdd s 0) (Fin.castAdd s 0)
  have hid := fuchs_hom_quadratic_identity p π π le_rfl
    (fun _ hy ↦ ((mem_fuchsMatrixGroup_iff p π _).mp hy).2) φ 0
  let ι := Fin 1 × Fin s
  have hCX : ∀ (c : ℚ) (a : ι),
      MvPolynomial.C c * MvPolynomial.X a = MvPolynomial.monomial (Finsupp.single a 1) c :=
    fun c a ↦ by
      rw [show (MvPolynomial.X a : MvPolynomial ι ℚ) = MvPolynomial.monomial (Finsupp.single a 1) 1
        from rfl, MvPolynomial.C_mul_monomial, mul_one]
  have hMX : ∀ (c : ℚ) (a b : ι),
      MvPolynomial.monomial (Finsupp.single a 1) c * MvPolynomial.X b =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) c :=
    fun c a b ↦ by
      rw [show (MvPolynomial.X b : MvPolynomial ι ℚ) = MvPolynomial.monomial (Finsupp.single b 1) 1
        from rfl, MvPolynomial.monomial_mul_monomial, mul_one]
  have hP : ∀ j₂ : Fin s,
      MvPolynomial.monomial (0 : ι →₀ ℕ) (A (Fin.castAdd s 0) (Fin.natAdd 1 j₂)) +
        (∑ j₁ : Fin s, MvPolynomial.monomial (Finsupp.single ((0 : Fin 1), j₁) 1)
          (A (Fin.natAdd 1 j₁) (Fin.natAdd 1 j₂))) -
        MvPolynomial.monomial (Finsupp.single ((0 : Fin 1), j₂) 1) κ -
        (∑ j₁ : Fin s, MvPolynomial.monomial
          (Finsupp.single ((0 : Fin 1), j₁) 1 + Finsupp.single ((0 : Fin 1), j₂) 1)
          (A (Fin.natAdd 1 j₁) (Fin.castAdd s 0))) = 0 := fun j₂ ↦ by
    have h0 : (MvPolynomial.C (A (Fin.castAdd s 0) (Fin.natAdd 1 j₂)) +
        (∑ j₁ : Fin s, MvPolynomial.C (A (Fin.natAdd 1 j₁) (Fin.natAdd 1 j₂)) *
          MvPolynomial.X ((0 : Fin 1), j₁)) -
        (MvPolynomial.C κ + ∑ j₁ : Fin s, MvPolynomial.C (A (Fin.natAdd 1 j₁) (Fin.castAdd s 0)) *
          MvPolynomial.X ((0 : Fin 1), j₁)) * MvPolynomial.X ((0 : Fin 1), j₂) :
          MvPolynomial ι ℚ) = 0 := by
      apply algebraicIndependent_iff_injective_aeval.mp hπ; rw [map_zero]
      simp only [map_sub, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        eq_ratCast]
      have hid' := hid j₂
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hid'
      have hm : ∀ (j₁ : Fin s) (c : ℚ_[p]),
          (π 0 j₁ : ℚ_[p]) * c = c * (π 0 j₁ : ℚ_[p]) := fun _ _ ↦ mul_comm _ _
      simpa only [κ, hm] using hid'
    simp only [add_mul, Finset.sum_mul, sub_add_eq_sub_sub, hCX, hMX] at h0
    rw [MvPolynomial.C_apply] at h0; exact h0
  let deg : (ι →₀ ℕ) → ℕ := fun m ↦ ∑ x : ι, m x
  have hdeg0 : deg 0 = 0 := by simp [deg]
  have hdeg1 : ∀ a : ι, deg (Finsupp.single a 1) = 1 := fun a ↦ by simp [deg]
  have hdeg2 : ∀ a b : ι, deg (Finsupp.single a 1 + Finsupp.single b 1) = 2 := fun a b ↦ by
    simp [deg, Finset.sum_add_distrib]
  have hT12 : ∀ j₂ : Fin s, A (Fin.castAdd s 0) (Fin.natAdd 1 j₂) = 0 := fun j₂ ↦ by
    have hc := congrArg (MvPolynomial.lcoeff ℚ 0) (hP j₂)
    have hne1 : ∀ a : ι, Finsupp.single a 1 ≠ (0 : ι →₀ ℕ) := fun a h ↦ by
      have := congrArg deg h; rw [hdeg1, hdeg0] at this; omega
    have hne2 : ∀ a b : ι, Finsupp.single a 1 + Finsupp.single b 1 ≠ (0 : ι →₀ ℕ) := fun a b h ↦ by
      have := congrArg deg h; rw [hdeg2, hdeg0] at this; omega
    simpa [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, hne1, hne2] using hc
  have hT21 : ∀ j₁ : Fin s, A (Fin.natAdd 1 j₁) (Fin.castAdd s 0) = 0 := fun j₁ ↦ by
    let j₂ : Fin s := ⟨0, hs⟩
    let m₀ : ι →₀ ℕ := Finsupp.single ((0 : Fin 1), j₁) 1 + Finsupp.single ((0 : Fin 1), j₂) 1
    have hc := congrArg (MvPolynomial.lcoeff ℚ m₀) (hP j₂)
    have hne0 : (0 : ι →₀ ℕ) ≠ m₀ := fun h ↦ by
      have := congrArg deg h; rw [hdeg0, hdeg2] at this; omega
    have hne1 : ∀ a : ι, Finsupp.single a 1 ≠ m₀ := fun a h ↦ by
      have := congrArg deg h; rw [hdeg1, hdeg2] at this; omega
    simp only [map_sub, map_add, map_sum, map_zero, MvPolynomial.lcoeff_apply,
      MvPolynomial.coeff_monomial, hne0, ↓reduceIte, hne1, Finset.sum_const_zero,
      add_zero, sub_zero, zero_sub, neg_eq_zero] at hc
    rw [Finset.sum_eq_single j₁] at hc
    · simpa [m₀] using hc
    · intro j₁' _ hne; rw [ite_eq_right_iff]; intro h
      exact absurd (Prod.ext_iff.mp ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp
        (add_right_cancel h))).2 hne
    · intro hj; exact absurd (Finset.mem_univ j₁) hj
  have hT22 : ∀ j₁ j₂ : Fin s,
      A (Fin.natAdd 1 j₁) (Fin.natAdd 1 j₂) = if j₂ = j₁ then κ else 0 := fun j₁ j₂ ↦ by
    let m₀ : ι →₀ ℕ := Finsupp.single ((0 : Fin 1), j₁) 1
    have hc := congrArg (MvPolynomial.lcoeff ℚ m₀) (hP j₂)
    have hne0 : (0 : ι →₀ ℕ) ≠ m₀ := fun h ↦ by
      have := congrArg deg h; rw [hdeg0, hdeg1] at this; omega
    have hne2 : ∀ a b : ι, Finsupp.single a 1 + Finsupp.single b 1 ≠ m₀ := fun a b h ↦ by
      have := congrArg deg h; rw [hdeg2, hdeg1] at this; omega
    simp only [map_sub, map_add, map_sum, map_zero, MvPolynomial.lcoeff_apply,
      MvPolynomial.coeff_monomial, hne0, ↓reduceIte, hne2, Finset.sum_const_zero,
      zero_add, sub_zero] at hc
    rw [Finset.sum_eq_single j₁] at hc
    · have heq : (Finsupp.single ((0 : Fin 1), j₂) 1 = m₀) ↔ j₂ = j₁ :=
        ⟨fun h ↦ (Prod.ext_iff.mp ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h)).2,
         fun h ↦ h ▸ rfl⟩
      simp only [m₀, ite_true, heq] at hc
      exact sub_eq_zero.mp hc
    · intro j₁' _ hne; rw [ite_eq_right_iff]; intro h
      exact absurd (Prod.ext_iff.mp
        ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h)).2 hne
    · intro hj; exact absurd (Finset.mem_univ j₁) hj
  have hφ_κ : ∀ (x : FuchsMatrixGroup p 1 s π) (m : Fin (1 + s)), (φ x).1 m = κ * x.1 m := by
    intro x m
    rw [matrix_eq_of_stdBasis_mem (stdBasis_mem_fuchsMatrixGroup p π) φ x m]
    change ∑ k : Fin (1 + s), x.1 k * A k m = κ * x.1 m
    rw [Fin.sum_univ_add]
    refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) m
    · have hi' : i' = 0 := Subsingleton.elim i' 0
      subst hi'
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [Finset.sum_eq_zero fun j₁ _ ↦ by simp [A, hT21 j₁], add_zero, mul_comm]
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hT12, mul_zero,
        zero_add, hT22]
      rw [Finset.sum_eq_single j'] <;> simp (config := { contextual := true }) [eq_comm, mul_comm]
  let j₀ : Fin s := ⟨0, hs⟩
  let b : FuchsMatrixGroup p 1 s π :=
    ⟨stdBasis (1 + s) (Fin.natAdd 1 j₀), stdBasis_mem_fuchsMatrixGroup p π _⟩
  have hmem_b := (mem_fuchsMatrixGroup_iff p π (φ b).1).mp (φ b).2
  have hκ_inv : κ ∈ Rat.addSubgroupInvPrime p := by
    simpa [b, hφ_κ b (Fin.natAdd 1 j₀)] using hmem_b.1 (Fin.natAdd 1 j₀)
  have hκ_norm : ‖(κ : ℚ_[p])‖ ≤ 1 := by
    have h0_c : (φ b).1 (Fin.castAdd s 0) = 0 := by simp [b, hφ_κ b, fin_castAdd_ne_natAdd 0 j₀]
    have hj_c : (φ b).1 (Fin.natAdd 1 j₀) = κ := by simp [b, hφ_κ b]
    simpa [h0_c, hj_c] using hmem_b.2 j₀
  obtain ⟨k, hk⟩ := exists_intCast_of_mem_invPrime_of_norm_le_one p hκ_inv hκ_norm
  exact ⟨k, fun x ↦ Subtype.ext (funext fun m ↦ by simp [hφ_κ x m, hk, zsmul_eq_mul])⟩

end HomAndEndRigidity

end Papers.arxiv_2307_16224
