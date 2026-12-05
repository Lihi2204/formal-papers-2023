module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07580.HookLR
public import Papers.arxiv_2301_07580.SylowTwo

import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Sylow $2$-Subgroup Character Degrees, Hook-Degree Sets $\mathcal{H}_n^k$, and Thresholds $\tau_n$

This module formalizes in Lean under standard Lean axioms the Sylow $2$-subgroup character-degree
theory and hook-degree infrastructure from Section 5 of Eugenio Giannelli and Giada Volpato,
*Sylow branching coefficients and hook partitions* (`arXiv:2301.07580v1`):

1. **Hook-degree sets $\mathcal{H}_n^k$ and conjugation closure** (`main.tex:347–354`):
   `sylowConstituentsOfTwoPowDeg`, `hookDegreeSet`, `hookDegreeSetTwoPow`, `hookDegreeSetCanon`,
   Sylow independence (`hookDegreeSet_eq`, `natCard_sylowConstituentsOfTwoPowDeg_eq`), and
   conjugation invariance (`natCard_sylowConstituentsOfTwoPowDeg_conjugate`,
   `conj_mem_hookDegreeSet_iff`).
2. **Character-constituent restriction bridges**: `branchingCoeff_binarySylow_prodChar`,
   `prodChar_mem_irreducibleConstituents_binarySylow_iff`,
   `wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_iff`, and
   `exists_wreathExtendChar_mem_irreducibleConstituents_sylowTwoPow_iff`.
3. **Maximal degree exponents $\alpha_{2^t}$ and $\alpha_n$** (`def: alphan`, `main.tex:390–394`):
   `alphaTwoPow`, `alphaNat`, closed-form values, and recurrence for $t \ge 3$.
4. **Character degrees of $P_n$** (`prop: cd_n`, `main.tex:396–421`): `sylowFourDegTwoCharGroup`,
   `existsUnique_degTwo_sylowTwoPowGroup_two`, `existsUnique_degTwo_sylowTwo_four`,
   `characterDegrees_sylowTwo_eq`, and `three_le_card_maxDegree_sylowTwo`.
5. **Hook-diamond inclusions** (`lem: O_diamond_2power`, `lem: O_diamond_general`,
   `main.tex:525–541`): `hookDiamond_hookDegreeSet_twoPow_succ_subset`,
   `hookDiamond_hookDegreeSet_twoPow_subset`, and `multiHookDiamond_hookDegreeSet_subset`.
6. **Maximal-degree threshold sequence $\tau_n$** (`main.tex:680–686`): `tauBound`, recurrence,
   box-range bounds, and majority inequalities.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2301.07580v1`), Section 5.
In `main.tex:408`, the inductive step writes $|\mathrm{Lin}(P_{2^t})| = 2^t > 2$ and
$L, L' \in \mathrm{Lin}(P_{2^t})$ where $P_{2^{t-1}}$ (with $|\mathrm{Lin}(P_{2^{t-1}})| =
2^{t-1} \ge 8 > 2$) is intended; the formal proof uses $P_{2^{t-1}}$. In `main.tex:680–686`,
$\tau_n$ is stated for $n \ge 1$ and extended here by $\tau_0 = 1$ for odd binary expansions.
-/

@[expose] public section

open CategoryTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2301_07580

/-! ### Section 1: Hook-Degree Sets $\mathcal{H}_n^k$, Sylow Independence, and Conjugation -/

/-- The set of irreducible constituents of $\chi^\lambda\downarrow_P$ having degree $2^k$. -/
noncomputable def sylowConstituentsOfTwoPowDeg {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    (lam : n.Partition) (k : ℕ) : Set (P.toSubgroup → ℂ) :=
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
  {φ ∈ TauCeti.irreducibleConstituents ℂ
    (P.toSubgroup.resFDRep (TauCeti.spechtModuleℂ lam)).character | φ 1 = (2 ^ k : ℂ)}

/-- Defining equation for `sylowConstituentsOfTwoPowDeg`. -/
theorem sylowConstituentsOfTwoPowDeg_def {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    (lam : n.Partition) (k : ℕ) :
    sylowConstituentsOfTwoPowDeg P lam k =
      let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
      {φ ∈ TauCeti.irreducibleConstituents ℂ
        (P.toSubgroup.resFDRep (TauCeti.spechtModuleℂ lam)).character | φ 1 = (2 ^ k : ℂ)} := rfl

/-- Membership characterization for `sylowConstituentsOfTwoPowDeg`. -/
@[simp, grind =]
theorem mem_sylowConstituentsOfTwoPowDeg_iff {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    [hP : Fintype P.toSubgroup] {lam : n.Partition} {k : ℕ} {φ : P.toSubgroup → ℂ} :
    φ ∈ sylowConstituentsOfTwoPowDeg P lam k ↔
      φ ∈ TauCeti.irreducibleConstituents ℂ
        (P.toSubgroup.resFDRep (TauCeti.spechtModuleℂ lam)).character ∧ φ 1 = (2 ^ k : ℂ) := by
  cases Subsingleton.elim (Fintype.ofFinite P.toSubgroup) hP; rfl

/-- `sylowConstituentsOfTwoPowDeg P lam k` is finite. -/
theorem finite_sylowConstituentsOfTwoPowDeg {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    (lam : n.Partition) (k : ℕ) : (sylowConstituentsOfTwoPowDeg P lam k).Finite := by
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
  exact (TauCeti.finite_irreducibleConstituents ℂ _).subset fun _ h ↦ h.1

/-- Independence of `Nat.card (sylowConstituentsOfTwoPowDeg P lam k)` from $P$. -/
theorem natCard_sylowConstituentsOfTwoPowDeg_eq {n : ℕ}
    (P Q : Sylow 2 (Equiv.Perm (Fin n))) (lam : n.Partition) (k : ℕ) :
    Nat.card (sylowConstituentsOfTwoPowDeg P lam k) =
      Nat.card (sylowConstituentsOfTwoPowDeg Q lam k) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype P := Fintype.ofFinite P; let _ : Fintype Q := Fintype.ofFinite Q
  exact natCard_sylowConstituents_degree_eq P Q (TauCeti.spechtModuleℂ lam) (2 ^ k : ℂ)

/-- The set $\mathcal{H}_n^k$ of hook partitions $\lambda \in \mathcal{H}(n)$ such that
$\chi^\lambda\downarrow_P$ admits an irreducible constituent of degree $2^k$. -/
noncomputable def hookDegreeSet {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) (k : ℕ) :
    Set n.Partition :=
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
  {lam ∈ hookPartitions n |
    ∃ φ ∈ TauCeti.irreducibleConstituents ℂ
      (P.toSubgroup.resFDRep (TauCeti.spechtModuleℂ lam)).character, φ 1 = (2 ^ k : ℂ)}

/-- Canonical shorthand $\mathcal{H}_{2^n}^k$ on `sylowTwoPow n`. -/
noncomputable abbrev hookDegreeSetTwoPow (n k : ℕ) : Set (2 ^ n).Partition :=
  hookDegreeSet (sylowTwoPow n) k
/-- Canonical shorthand $\mathcal{H}_n^k$ on `binarySylow n`. -/
noncomputable abbrev hookDegreeSetCanon (n k : ℕ) : Set n.Partition :=
  hookDegreeSet (binarySylow n) k

/-- Defining equation for `hookDegreeSet`. -/
theorem hookDegreeSet_def {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) (k : ℕ) :
    hookDegreeSet P k =
      let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
      {lam ∈ hookPartitions n |
        ∃ φ ∈ TauCeti.irreducibleConstituents ℂ
          (P.toSubgroup.resFDRep (TauCeti.spechtModuleℂ lam)).character, φ 1 = (2 ^ k : ℂ)} := rfl

/-- Membership characterization for `hookDegreeSet`. -/
@[simp, grind =]
theorem mem_hookDegreeSet_iff {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    [hP : Fintype P.toSubgroup] {k : ℕ} {lam : n.Partition} :
    lam ∈ hookDegreeSet P k ↔
      lam ∈ hookPartitions n ∧
        ∃ φ ∈ TauCeti.irreducibleConstituents ℂ
          (P.toSubgroup.resFDRep (TauCeti.spechtModuleℂ lam)).character, φ 1 = (2 ^ k : ℂ) := by
  cases Subsingleton.elim (Fintype.ofFinite P.toSubgroup) hP; rfl

/-- Membership characterization for `hookDegreeSet (sylowTwoPow n) k` on `sylowTwoPowSubgroup n`. -/
theorem mem_hookDegreeSet_sylowTwoPow_iff {n k : ℕ} [hP : Fintype (sylowTwoPowSubgroup n)]
    {lam : (2 ^ n).Partition} :
    lam ∈ hookDegreeSet (sylowTwoPow n) k ↔ lam ∈ hookPartitions (2 ^ n) ∧
      ∃ φ ∈ TauCeti.irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ lam)).character,
        φ 1 = (2 ^ k : ℂ) := by
  cases Subsingleton.elim (Fintype.ofFinite (sylowTwoPow n).toSubgroup) hP; rfl

/-- Membership characterization for `hookDegreeSet (binarySylow n) k` on `binarySylowSubgroup n`. -/
theorem mem_hookDegreeSet_binarySylow_iff {n k : ℕ} [hP : Fintype (binarySylowSubgroup n)]
    {lam : n.Partition} :
    lam ∈ hookDegreeSet (binarySylow n) k ↔ lam ∈ hookPartitions n ∧
      ∃ φ ∈ TauCeti.irreducibleConstituents ℂ
        ((binarySylowSubgroup n).resFDRep (TauCeti.spechtModuleℂ lam)).character,
        φ 1 = (2 ^ k : ℂ) := by
  cases Subsingleton.elim (Fintype.ofFinite (binarySylow n).toSubgroup) hP; rfl

/-- Every element of `hookDegreeSet P k` is a hook partition. -/
theorem hookDegreeSet_subset_hookPartitions {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) (k : ℕ) :
    hookDegreeSet P k ⊆ hookPartitions n := fun _ h ↦ h.1

/-- Membership in `hookDegreeSet P k` via nonemptiness of `sylowConstituentsOfTwoPowDeg P lam k`. -/
theorem mem_hookDegreeSet_iff_nonempty {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    {k : ℕ} {lam : n.Partition} :
    lam ∈ hookDegreeSet P k ↔
      lam ∈ hookPartitions n ∧ (sylowConstituentsOfTwoPowDeg P lam k).Nonempty := by
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup; simp [Set.Nonempty]

/-- Membership in `hookDegreeSet P k` via `0 < Nat.card (sylowConstituentsOfTwoPowDeg P lam k)`. -/
theorem mem_hookDegreeSet_iff_natCard_pos {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    {k : ℕ} {lam : n.Partition} :
    lam ∈ hookDegreeSet P k ↔
      lam ∈ hookPartitions n ∧ 0 < Nat.card (sylowConstituentsOfTwoPowDeg P lam k) := by
  rw [mem_hookDegreeSet_iff_nonempty]
  have hfin := (finite_sylowConstituentsOfTwoPowDeg P lam k).to_subtype
  exact and_congr_right fun _ ↦ by rw [Nat.card_pos_iff, Set.nonempty_coe_sort, and_iff_left hfin]

/-- Independence of `hookDegreeSet P k` from the choice of Sylow $2$-subgroup $P$. -/
theorem hookDegreeSet_eq {n : ℕ} (P Q : Sylow 2 (Equiv.Perm (Fin n))) (k : ℕ) :
    hookDegreeSet P k = hookDegreeSet Q k := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype P := Fintype.ofFinite P; let _ : Fintype Q := Fintype.ofFinite Q
  ext lam; rw [mem_hookDegreeSet_iff, mem_hookDegreeSet_iff]
  exact and_congr_right fun _ ↦
    exists_sylowConstituent_degree_iff P Q (TauCeti.spechtModuleℂ lam) (2 ^ k : ℂ)

private def signLinearCharSubgroup {n : ℕ} (K : Subgroup (Equiv.Perm (Fin n))) : K → ℂ :=
  fun x ↦ ((Equiv.Perm.sign (x : Equiv.Perm (Fin n)) : ℤ) : ℂ)

/-- Partition conjugation preserves the number of irreducible constituents of degree $2^k$. -/
theorem natCard_sylowConstituentsOfTwoPowDeg_conjugate {n : ℕ}
    (P : Sylow 2 (Equiv.Perm (Fin n))) (lam : n.Partition) (k : ℕ) :
    Nat.card (sylowConstituentsOfTwoPowDeg P lam.conjugate k) =
      Nat.card (sylowConstituentsOfTwoPowDeg P lam k) := by
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
  let sgn := signLinearCharSubgroup P.toSubgroup
  have hsgn : sgn ∈ linearCharacters P.toSubgroup := mem_linearCharacters_iff_exists_hom.mpr
    ⟨(Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Equiv.Perm.sign.comp P.toSubgroup.subtype),
      funext fun x ↦ by simp [sgn, signLinearCharSubgroup]⟩
  have hchar : (P.toSubgroup.resFDRep (TauCeti.spechtModuleℂ lam.conjugate)).character =
      (P.toSubgroup.resFDRep (TauCeti.spechtModuleℂ lam)).character * sgn := funext fun x ↦ by
    change (TauCeti.spechtModuleℂ lam.conjugate).character (x : Equiv.Perm (Fin n)) =
      (TauCeti.spechtModuleℂ lam).character (x : Equiv.Perm (Fin n)) * sgn x
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.character_spechtModuleℂ_intCast,
      TauCeti.spechtChar_conjugate, Int.cast_mul, mul_comm]; rfl
  have hcancel : ∀ f : P.toSubgroup → ℂ, f * sgn * sgn = f := fun f ↦ funext fun x ↦ by
    have hsq : sgn x * sgn x = 1 := by
      simp only [sgn, signLinearCharSubgroup, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    simp only [Pi.mul_apply, mul_assoc, hsq, mul_one]
  refine (Nat.card_congr
    { toFun := fun φ ↦ ⟨φ.1 * sgn, by
        have hφ := (mem_sylowConstituentsOfTwoPowDeg_iff P).mp φ.2
        rw [mem_sylowConstituentsOfTwoPowDeg_iff, hchar,
          mul_mem_irreducibleConstituents_mul_iff hsgn]
        exact ⟨hφ.1, by rw [Pi.mul_apply, hsgn.2, mul_one, hφ.2]⟩⟩
      invFun := fun ψ ↦ ⟨ψ.1 * sgn, by
        have hψ := (mem_sylowConstituentsOfTwoPowDeg_iff P).mp ψ.2
        have hmem := hψ.1
        rw [hchar, ← hcancel ψ.1, mul_mem_irreducibleConstituents_mul_iff hsgn] at hmem
        exact (mem_sylowConstituentsOfTwoPowDeg_iff P).mpr
          ⟨hmem, by rw [Pi.mul_apply, hsgn.2, mul_one, hψ.2]⟩⟩
      left_inv := fun φ ↦ Subtype.ext (hcancel φ.1)
      right_inv := fun ψ ↦ Subtype.ext (hcancel ψ.1) }).symm

/-- `hookDegreeSet P k` is closed under partition conjugation. -/
theorem conj_mem_hookDegreeSet_iff {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) (k : ℕ)
    {lam : n.Partition} : lam.conjugate ∈ hookDegreeSet P k ↔ lam ∈ hookDegreeSet P k := by
  rw [mem_hookDegreeSet_iff_natCard_pos, mem_hookDegreeSet_iff_natCard_pos,
    conj_mem_hookPartitions_iff, natCard_sylowConstituentsOfTwoPowDeg_conjugate]

/-! ### Section 2: Character-Constituent Restriction Bridge Lemmas -/

private theorem sum_ne_zero_iff_exists {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ≠ 0 ↔ ∃ i ∈ s, f i ≠ 0 := by
  simp [Finset.sum_eq_zero_iff]

private theorem branchingCoeff_compPiRange_spechtModuleℂ {k n : ℕ} (α : Fin k → ℕ)
    (hα : ∑ i, α i = n) {G : Fin k → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (ι : ∀ i : Fin k, G i →* Equiv.Perm (Fin (α i))) (hι : ∀ i, Function.Injective (ι i))
    (lam : n.Partition) {φ : ∀ i : Fin k, G i → ℂ}
    (hφ : ∀ i, φ i ∈ TauCeti.irreducibleCharacters ℂ (G i)) :
    let Φ : (∀ i : Fin k, G i) →* Equiv.Perm (Fin n) :=
      (compPermHom α hα).comp (MonoidHom.piMap ι)
    have hΦ : Function.Injective Φ :=
      (compPermHom_injective α hα).comp fun _ _ h ↦ funext fun i ↦ hι i (congrFun h i)
    branchingCoeff Φ.range (TauCeti.spechtModuleℂ lam)
        ((fun g : ∀ i, G i ↦ ∏ i, φ i (g i)) ∘ (MonoidHom.ofInjective hΦ).symm) =
      ∑ mu : (∀ i : Fin k, (α i).Partition),
        multiLR α hα lam mu *
          ∏ i : Fin k, branchingCoeff (ι i).range (TauCeti.spechtModuleℂ (mu i))
            (φ i ∘ (MonoidHom.ofInjective (hι i)).symm) := by
  classical
  intro Φ hΦ
  let eB : (∀ i, G i) ≃* Φ.range := MonoidHom.ofInjective hΦ
  let eI : ∀ i : Fin k, G i ≃* (ι i).range := fun i ↦ MonoidHom.ofInjective (hι i)
  let _ : ∀ i, Fintype (G i) := fun i ↦ Fintype.ofFinite (G i)
  let _ : Fintype Φ.range := Fintype.ofFinite Φ.range
  let _ : ∀ i, Fintype (ι i).range := fun i ↦ Fintype.ofFinite (ι i).range
  let ψ : (∀ i, G i) → ℂ := fun g ↦ ∏ i, φ i (g i)
  have hψB : (ψ ∘ eB.symm) ∈ TauCeti.irreducibleCharacters ℂ Φ.range :=
    comp_mem_irreducibleCharacters_of_mulEquiv eB.symm
      (mem_irreducibleCharacters_depPi_iff.mpr ⟨φ, hφ, rfl⟩)
  have hφB : ∀ i, (φ i ∘ (eI i).symm) ∈ TauCeti.irreducibleCharacters ℂ (ι i).range := fun i ↦
    comp_mem_irreducibleCharacters_of_mulEquiv (eI i).symm (hφ i)
  apply Nat.cast_injective (R := ℂ)
  rw [cast_branchingCoeff Φ.range (TauCeti.spechtModuleℂ lam) hψB,
    ← Nat.card_congr eB.toEquiv, Nat.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
  have hsumB : (∑ b : Φ.range, (TauCeti.spechtModuleℂ lam).character (b : Equiv.Perm (Fin n)) *
        (ψ ∘ eB.symm) b⁻¹) = ∑ g : (∀ i, G i),
        (TauCeti.spechtModuleℂ lam).character (compPermHom α hα (MonoidHom.piMap ι g)) *
          ∏ i, φ i (g i)⁻¹ :=
    (Fintype.sum_equiv eB.toEquiv _ _ fun g ↦ by
      simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Function.comp_apply, ← map_inv,
        eB.symm_apply_apply]; rfl).symm
  rw [hsumB]
  have hres : ∀ g : (∀ i, G i),
      (TauCeti.spechtModuleℂ lam).character (compPermHom α hα (MonoidHom.piMap ι g)) =
        ∑ mu : (∀ i : Fin k, (α i).Partition), (multiLR α hα lam mu : ℂ) *
            ∏ i : Fin k, (TauCeti.spechtModuleℂ (mu i)).character (ι i (g i)) := fun g ↦ by
    simpa [MonoidHom.piMap_apply] using
      character_res_compPermHom_spechtModuleℂ α hα lam (MonoidHom.piMap ι g)
  simp_rw [hres, Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [mul_left_comm, Nat.cast_mul, Nat.cast_prod]; congr 1
  rw [← Fintype.prod_sum (fun (i : Fin k) (x : G i) ↦
      (TauCeti.spechtModuleℂ (mu i)).character (ι i x) * φ i x⁻¹), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [cast_branchingCoeff (ι i).range (TauCeti.spechtModuleℂ (mu i)) (hφB i),
    ← Nat.card_congr (eI i).toEquiv]; congr 1
  exact Fintype.sum_equiv (eI i).toEquiv _ _ fun x ↦ by
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Function.comp_apply, ← map_inv,
      (eI i).symm_apply_apply]; rfl

/-- Exact branching multiplicity of a product character on `binarySylowSubgroup n` in
$\chi^\lambda\downarrow_{P_n}$. -/
theorem branchingCoeff_binarySylow_prodChar {n : ℕ} (lam : n.Partition)
    {φ : ∀ i : Fin (binaryExponents n).length,
      sylowTwoPowGroup ((binaryExponents n).get i) → ℂ}
    (hφ : ∀ i : Fin (binaryExponents n).length,
      φ i ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup ((binaryExponents n).get i))) :
    branchingCoeff (binarySylowSubgroup n) (TauCeti.spechtModuleℂ lam)
        ((fun g : binarySylowGroup n ↦ ∏ i, φ i (g i)) ∘ (binarySylowMulEquiv n).symm) =
      ∑ mu : (∀ i : Fin (binaryExponents n).length, (binaryBlockSizes n i).Partition),
        multiLR (binaryBlockSizes n) (sum_binaryBlockSizes n) lam mu *
          ∏ i : Fin (binaryExponents n).length,
            branchingCoeff (sylowTwoPowSubgroup ((binaryExponents n).get i))
              (TauCeti.spechtModuleℂ (mu i))
              (φ i ∘ (sylowTwoPowMulEquiv ((binaryExponents n).get i)).symm) :=
  branchingCoeff_compPiRange_spechtModuleℂ (binaryBlockSizes n) (sum_binaryBlockSizes n)
    (fun _ ↦ TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 _)
    (fun _ ↦ TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm_injective 2 _) lam hφ

/-- Character-constituent restriction bridge for `binarySylowSubgroup n`. -/
theorem prodChar_mem_irreducibleConstituents_binarySylow_iff {n : ℕ}
    [Fintype (binarySylowSubgroup n)]
    [∀ i : Fin (binaryExponents n).length,
      Fintype (sylowTwoPowSubgroup ((binaryExponents n).get i))]
    (lam : n.Partition)
    {φ : ∀ i : Fin (binaryExponents n).length,
      sylowTwoPowGroup ((binaryExponents n).get i) → ℂ}
    (hφ : ∀ i : Fin (binaryExponents n).length,
      φ i ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup ((binaryExponents n).get i))) :
    ((fun g : binarySylowGroup n ↦ ∏ i, φ i (g i)) ∘ (binarySylowMulEquiv n).symm) ∈
        TauCeti.irreducibleConstituents ℂ
          ((binarySylowSubgroup n).resFDRep (TauCeti.spechtModuleℂ lam)).character ↔
      ∃ mu : (∀ i : Fin (binaryExponents n).length, (binaryBlockSizes n i).Partition),
        multiLR (binaryBlockSizes n) (sum_binaryBlockSizes n) lam mu ≠ 0 ∧
        ∀ i : Fin (binaryExponents n).length,
          (φ i ∘ (sylowTwoPowMulEquiv ((binaryExponents n).get i)).symm) ∈
            TauCeti.irreducibleConstituents ℂ
              ((sylowTwoPowSubgroup ((binaryExponents n).get i)).resFDRep
                (TauCeti.spechtModuleℂ (mu i))).character := by
  rw [← branchingCoeff_ne_zero_iff, branchingCoeff_binarySylow_prodChar lam hφ,
    sum_ne_zero_iff_exists]
  constructor
  · rintro ⟨mu, -, hne⟩
    refine ⟨mu, left_ne_zero_of_mul hne, fun i ↦ (branchingCoeff_ne_zero_iff _ _ _).mp ?_⟩
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) i (Finset.mem_univ i)
  · rintro ⟨mu, hlr, hconst⟩
    exact ⟨mu, Finset.mem_univ mu, mul_ne_zero hlr <|
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (branchingCoeff_ne_zero_iff _ _ _).mpr (hconst i)⟩

/-- Hook-partition refinement of `prodChar_mem_irreducibleConstituents_binarySylow_iff`. -/
theorem prodChar_mem_irreducibleConstituents_binarySylow_hook_iff {n : ℕ}
    [Fintype (binarySylowSubgroup n)]
    [∀ i : Fin (binaryExponents n).length,
      Fintype (sylowTwoPowSubgroup ((binaryExponents n).get i))]
    {lam : n.Partition} (hlam : lam ∈ hookPartitions n)
    {φ : ∀ i : Fin (binaryExponents n).length,
      sylowTwoPowGroup ((binaryExponents n).get i) → ℂ}
    (hφ : ∀ i : Fin (binaryExponents n).length,
      φ i ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup ((binaryExponents n).get i))) :
    ((fun g : binarySylowGroup n ↦ ∏ i, φ i (g i)) ∘ (binarySylowMulEquiv n).symm) ∈
        TauCeti.irreducibleConstituents ℂ
          ((binarySylowSubgroup n).resFDRep (TauCeti.spechtModuleℂ lam)).character ↔
      ∃ mu : (∀ i : Fin (binaryExponents n).length, (binaryBlockSizes n i).Partition),
        (∀ i, mu i ∈ hookPartitions (binaryBlockSizes n i)) ∧
        multiLR (binaryBlockSizes n) (sum_binaryBlockSizes n) lam mu ≠ 0 ∧
        ∀ i : Fin (binaryExponents n).length,
          (φ i ∘ (sylowTwoPowMulEquiv ((binaryExponents n).get i)).symm) ∈
            TauCeti.irreducibleConstituents ℂ
              ((sylowTwoPowSubgroup ((binaryExponents n).get i)).resFDRep
                (TauCeti.spechtModuleℂ (mu i))).character := by
  rw [prodChar_mem_irreducibleConstituents_binarySylow_iff lam hφ]
  exact ⟨fun ⟨mu, hlr, hc⟩ ↦ ⟨mu, mem_hookPartitions_of_multiLR_ne_zero _ _ hlam hlr, hlr, hc⟩,
    fun ⟨mu, _, hlr, hc⟩ ↦ ⟨mu, hlr, hc⟩⟩

private abbrev baseSubgroupTwoPow (n : ℕ) :
    Subgroup (TauCeti.PermutationWreathProduct
      (sylowTwoPowGroup n) (Multiplicative (ZMod 2)) (ZMod 2)) :=
  TauCeti.PermutationWreathProduct.baseSubgroup
    (D := sylowTwoPowGroup n) (Q := Multiplicative (ZMod 2)) (X := ZMod 2)

private noncomputable def sylowTwoPowBaseMulEquiv (n : ℕ) :
    baseSubgroupTwoPow n ≃* sylowTwoPowBaseSubgroup n :=
  MonoidHom.ofInjective (f := ((TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2
      (n + 1)).comp (baseSubgroupTwoPow n).subtype))
    ((TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm_injective 2 (n + 1)).comp
      Subtype.val_injective) |>.trans
    (MulEquiv.subgroupCongr (by
      ext x
      exact ⟨fun ⟨⟨w, hw⟩, h⟩ ↦ ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨⟨w, hw⟩, h⟩⟩))

private def twoPowBlockHom (n : ℕ) :
    ∀ _ : Fin 2, sylowTwoPowGroup n →* Equiv.Perm (Fin (2 ^ n)) :=
  fun _ ↦ TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n

private theorem basePairChar_mem_irreducibleConstituents_base_iff {n : ℕ}
    [Fintype (baseSubgroupTwoPow n)] [Fintype (sylowTwoPowSubgroup n)]
    (lam : (2 ^ (n + 1)).Partition) {φ₁ φ₂ : sylowTwoPowGroup n → ℂ}
    (hφ₁ : φ₁ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup n))
    (hφ₂ : φ₂ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup n)) :
    (fun b : baseSubgroupTwoPow n ↦ φ₁ (b.1.left 0) * φ₂ (b.1.left 1)) ∈
        TauCeti.irreducibleConstituents ℂ
          (((sylowTwoPowBaseSubgroup n).resFDRep (TauCeti.spechtModuleℂ lam)).character ∘
            sylowTwoPowBaseMulEquiv n) ↔
      ∃ μ₁ μ₂ : (2 ^ n).Partition,
        TauCeti.littlewoodRichardsonCoeff μ₁ μ₂
            (Equiv.cast (congrArg Nat.Partition (by rw [pow_succ, mul_two])) lam) ≠ 0 ∧
          (φ₁ ∘ (sylowTwoPowMulEquiv n).symm) ∈
            TauCeti.irreducibleConstituents ℂ
              ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ₁)).character ∧
          (φ₂ ∘ (sylowTwoPowMulEquiv n).symm) ∈
            TauCeti.irreducibleConstituents ℂ
              ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ₂)).character := by
  classical
  let _ : Fintype (sylowTwoPowBaseSubgroup n) := Fintype.ofFinite _
  let α : Fin 2 → ℕ := fun _ ↦ 2 ^ n
  have hα : ∑ _ : Fin 2, (2 ^ n) = 2 ^ (n + 1) := by rw [Finset.sum_const, Finset.card_fin]; ring
  let Φ : (∀ _ : Fin 2, sylowTwoPowGroup n) →* Equiv.Perm (Fin (2 ^ (n + 1))) :=
    (compPermHom α hα).comp (MonoidHom.piMap (twoPowBlockHom n))
  have hΦ : Function.Injective Φ :=
    (compPermHom_injective α hα).comp fun _ _ h ↦ funext fun i ↦
      TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm_injective 2 n (congrFun h i)
  let e2 : baseSubgroupTwoPow n ≃* (∀ _ : Fin 2, sylowTwoPowGroup n) :=
    { toFun := fun b i ↦ if i = 0 then b.1.left 0 else b.1.left 1
      invFun := fun g ↦ ⟨SemidirectProduct.inl (fun x : ZMod 2 ↦ if x = 0 then g 0 else g 1),
        by rw [TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff]; simp⟩
      left_inv := fun b ↦ Subtype.ext <| SemidirectProduct.ext (funext fun x ↦ by
          rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x with rfl | rfl <;> simp)
        ((TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff b.1).mp b.2).symm
      right_inv := fun g ↦ funext fun i ↦ by fin_cases i <;> simp
      map_mul' := fun b₁ b₂ ↦ funext fun i ↦ by
        have hb₁ : b₁.1.right = 1 :=
          (TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff b₁.1).mp b₁.2
        fin_cases i <;> simp [hb₁] }
  have hΦ_eq : ∀ b : baseSubgroupTwoPow n,
      Φ (e2 b) = (sylowTwoPowBaseMulEquiv n b : Equiv.Perm (Fin (2 ^ (n + 1)))) := fun b ↦ by
    have hbinl : b.1 = SemidirectProduct.inl b.1.left :=
      SemidirectProduct.ext rfl ((TauCeti.PermutationWreathProduct.mem_baseSubgroup_iff b.1).mp b.2)
    change compPermHom α hα _ =
      TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 (n + 1) b.1
    conv_rhs => rw [hbinl, iteratedCyclicWreathToPerm_two_succ_inl]
    apply Equiv.ext; intro y
    obtain ⟨⟨i, x⟩, rfl⟩ := (compBlockEquiv α hα).surjective y
    let p := TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm 2 n
    let tb := twoBlockPerm (p (b.1.left 0)) (p (b.1.left 1))
    let blk := compBlockEquiv ![2 ^ n, 2 ^ n] (sum_twoPowPair n)
    have hblk0 : ∀ z : Fin (2 ^ n), compBlockEquiv α hα ⟨0, z⟩ = blk ⟨0, z⟩ := fun z ↦ by
      ext; simp [blk, val_compBlockEquiv_apply, α]
    have hblk1 : ∀ z : Fin (2 ^ n), compBlockEquiv α hα ⟨1, z⟩ = blk ⟨1, z⟩ := fun z ↦ by
      ext; simp [blk, val_compBlockEquiv_apply, α]
    fin_cases i
    · have hl : compPermHom α hα (MonoidHom.piMap (twoPowBlockHom n) (e2 b))
          (compBlockEquiv α hα ⟨0, x⟩) = compBlockEquiv α hα ⟨0, p (b.1.left 0) x⟩ := by
        simp [e2, twoPowBlockHom, p]
      have hr : compPermHom ![2 ^ n, 2 ^ n] (sum_twoPowPair n) tb (blk ⟨0, x⟩) =
          blk ⟨0, p (b.1.left 0) x⟩ :=
        compPermHom_apply_compBlockEquiv ![2 ^ n, 2 ^ n] (sum_twoPowPair n) tb 0 x
      exact (hl.trans (hblk0 _)).trans (hr.symm.trans (congrArg _ (hblk0 x).symm))
    · have hl : compPermHom α hα (MonoidHom.piMap (twoPowBlockHom n) (e2 b))
          (compBlockEquiv α hα ⟨1, x⟩) = compBlockEquiv α hα ⟨1, p (b.1.left 1) x⟩ := by
        simp [e2, twoPowBlockHom, p]
      have hr : compPermHom ![2 ^ n, 2 ^ n] (sum_twoPowPair n) tb (blk ⟨1, x⟩) =
          blk ⟨1, p (b.1.left 1) x⟩ :=
        compPermHom_apply_compBlockEquiv ![2 ^ n, 2 ^ n] (sum_twoPowPair n) tb 1 x
      exact (hl.trans (hblk1 _)).trans (hr.symm.trans (congrArg _ (hblk1 x).symm))
  let eB : baseSubgroupTwoPow n ≃* Φ.range := e2.trans (MonoidHom.ofInjective hΦ)
  let _ : Fintype Φ.range := Fintype.ofFinite Φ.range
  let φF : ∀ _ : Fin 2, sylowTwoPowGroup n → ℂ := fun i ↦ if i = 0 then φ₁ else φ₂
  have hφF : ∀ i : Fin 2, φF i ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup n) := fun i ↦ by
    fin_cases i <;> simpa [φF]
  have hinj : ∀ _ : Fin 2, Function.Injective (twoPowBlockHom n ‹_›) :=
    fun _ ↦ TauCeti.PermutationWreathProduct.iteratedCyclicWreathToPerm_injective 2 n
  have hbc := branchingCoeff_compPiRange_spechtModuleℂ α hα (twoPowBlockHom n) hinj lam hφF
  have hcomp_eq : (fun b : baseSubgroupTwoPow n ↦ φ₁ (b.1.left 0) * φ₂ (b.1.left 1)) =
      ((fun g : ∀ _ : Fin 2, sylowTwoPowGroup n ↦ ∏ i : Fin 2, φF i (g i)) ∘
        (MonoidHom.ofInjective hΦ).symm) ∘ eB := funext fun b ↦ by
    simp only [Function.comp_apply, eB, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
      Fin.prod_univ_two, φF, e2]; simp
  have hres_eq : (((sylowTwoPowBaseSubgroup n).resFDRep (TauCeti.spechtModuleℂ lam)).character ∘
        sylowTwoPowBaseMulEquiv n) =
      (Φ.range.resFDRep (TauCeti.spechtModuleℂ lam)).character ∘ eB := funext fun b ↦ by
    change (TauCeti.spechtModuleℂ lam).character (sylowTwoPowBaseMulEquiv n b : _) =
      (TauCeti.spechtModuleℂ lam).character (Φ (e2 b))
    rw [hΦ_eq]
  rw [hcomp_eq, hres_eq, comp_mem_irreducibleConstituents_mulEquiv_iff,
    ← branchingCoeff_ne_zero_iff, hbc, sum_ne_zero_iff_exists]
  have hpow : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, mul_two]
  have hα_eq : α = ![2 ^ n, 2 ^ n] := funext fun i ↦ by fin_cases i <;> rfl
  have hlr_eq : ∀ mu : (∀ _ : Fin 2, (2 ^ n).Partition),
      multiLR α hα lam mu = TauCeti.littlewoodRichardsonCoeff (mu 0) (mu 1)
        (Equiv.cast (congrArg Nat.Partition hpow.symm) lam) := fun mu ↦ by
    let mu' : ∀ i : Fin 2, (![2 ^ n, 2 ^ n] i).Partition :=
      Fin.cons (α := fun i : Fin 2 ↦ (![2 ^ n, 2 ^ n] i).Partition) (mu 0)
        (Fin.cons (α := fun i : Fin 1 ↦ (![2 ^ n, 2 ^ n] i.succ).Partition) (mu 1)
          (fun i ↦ i.elim0))
    have hmlr : multiLR α hα lam mu = multiLR ![2 ^ n, 2 ^ n] (sum_twoPowPair n) lam mu' := by
      have : ∀ (β : Fin 2 → ℕ) (hβ : ∑ i, β i = 2 ^ (n + 1)) (h : α = β)
          (nu : ∀ i, (β i).Partition), (∀ i, nu i = cast (congrArg Nat.Partition (congrFun h i))
            (mu i)) → multiLR α hα lam mu = multiLR β hβ lam nu := by
        intro β hβ h nu hnu; subst h
        have : mu = nu := funext fun i ↦ (hnu i).symm
        subst this; rfl
      exact this _ _ hα_eq mu' fun i ↦ by fin_cases i <;> rfl
    exact hmlr.trans ((multiLR_cast ![2 ^ n, 2 ^ n] (sum_twoPowPair n) hpow.symm lam mu').symm.trans
      (multiLR_two (Equiv.cast (congrArg Nat.Partition hpow.symm) lam) (mu 0) (mu 1)))
  have hbc_step : ∀ (i : Fin 2) (ψ : sylowTwoPowGroup n → ℂ) (hψ : φF i = ψ)
      (μ : (2 ^ n).Partition),
      branchingCoeff (twoPowBlockHom n i).range (TauCeti.spechtModuleℂ μ)
          (φF i ∘ (MonoidHom.ofInjective (hinj i)).symm) ≠ 0 ↔
        (ψ ∘ (sylowTwoPowMulEquiv n).symm) ∈ TauCeti.irreducibleConstituents ℂ
          ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ)).character := by
    intro i ψ hψ μ; subst hψ
    let _ := (twoPowBlockHom n i).fintypeRange
    rw [branchingCoeff_ne_zero_iff]
    let eR : (twoPowBlockHom n i).range ≃* sylowTwoPowSubgroup n :=
      MulEquiv.subgroupCongr (by rw [sylowTwoPowSubgroup_def]; rfl)
    have hres : ((twoPowBlockHom n i).range.resFDRep (TauCeti.spechtModuleℂ μ)).character =
        ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ)).character ∘ eR :=
      funext fun _ ↦ rfl
    have hφeq : φF i ∘ (MonoidHom.ofInjective (hinj i)).symm =
        (φF i ∘ (sylowTwoPowMulEquiv n).symm) ∘ eR := funext fun x ↦ by
      refine congrArg (φF i) ?_
      rw [eq_comm, MulEquiv.symm_apply_eq]
      exact Subtype.ext ((coe_sylowTwoPowMulEquiv_apply n _).trans
        (MonoidHom.apply_ofInjective_symm (hinj i) x)).symm
    rw [hφeq, hres, comp_mem_irreducibleConstituents_mulEquiv_iff]
  constructor
  · rintro ⟨mu, -, hne⟩
    have hp := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hne)
    exact ⟨mu 0, mu 1, hlr_eq mu ▸ left_ne_zero_of_mul hne,
      (hbc_step 0 φ₁ (ite_eq_left rfl) (mu 0)).mp (hp 0 (Finset.mem_univ 0)),
      (hbc_step 1 φ₂ (ite_eq_right (by decide)) (mu 1)).mp (hp 1 (Finset.mem_univ 1))⟩
  · rintro ⟨μ₁, μ₂, hlr, hc₁, hc₂⟩
    let mu : ∀ _ : Fin 2, (2 ^ n).Partition := fun i ↦ if i = 0 then μ₁ else μ₂
    refine ⟨mu, Finset.mem_univ mu, mul_ne_zero (hlr_eq mu ▸ hlr) ?_⟩
    rw [Fin.prod_univ_two]
    exact mul_ne_zero ((hbc_step 0 φ₁ (ite_eq_left rfl) (mu 0)).mpr (by simpa [mu] using hc₁))
      ((hbc_step 1 φ₂ (ite_eq_right (by decide)) (mu 1)).mpr (by simpa [mu] using hc₂))

private theorem mem_irreducibleConstituents_base_iff_exists_lyingOver {n : ℕ}
    [Fintype (baseSubgroupTwoPow n)] [Fintype (sylowTwoPowSubgroup (n + 1))]
    [Fintype (TauCeti.PermutationWreathProduct
      (sylowTwoPowGroup n) (Multiplicative (ZMod 2)) (ZMod 2))]
    (lam : (2 ^ (n + 1)).Partition) (ψ : baseSubgroupTwoPow n → ℂ) :
    ψ ∈ TauCeti.irreducibleConstituents ℂ
        (((sylowTwoPowBaseSubgroup n).resFDRep (TauCeti.spechtModuleℂ lam)).character ∘
          sylowTwoPowBaseMulEquiv n) ↔
      ∃ θ : TauCeti.PermutationWreathProduct
          (sylowTwoPowGroup n) (Multiplicative (ZMod 2)) (ZMod 2) → ℂ,
        (θ ∘ (sylowTwoPowMulEquiv (n + 1)).symm) ∈
          TauCeti.irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup (n + 1)).resFDRep (TauCeti.spechtModuleℂ lam)).character ∧
        θ ∈ irrLyingOver (baseSubgroupTwoPow n) ψ := by
  let _ : Fintype (sylowTwoPowBaseSubgroup n) := Fintype.ofFinite _
  have hψeq : (ψ ∘ (sylowTwoPowBaseMulEquiv n).symm) ∘ sylowTwoPowBaseMulEquiv n = ψ :=
    funext fun b ↦ congrArg ψ ((sylowTwoPowBaseMulEquiv n).symm_apply_apply b)
  have hinc : ∀ b : baseSubgroupTwoPow n,
      Subgroup.inclusion (sylowTwoPowBaseSubgroup_le_sylowTwoPowSubgroup n)
        (sylowTwoPowBaseMulEquiv n b) =
        (sylowTwoPowMulEquiv (n + 1) (b.1 : sylowTwoPowGroup (n + 1))) :=
    fun _ ↦ Subtype.ext rfl
  have h1 : ψ ∈ TauCeti.irreducibleConstituents ℂ
      (((sylowTwoPowBaseSubgroup n).resFDRep (TauCeti.spechtModuleℂ lam)).character ∘
        sylowTwoPowBaseMulEquiv n) ↔ (ψ ∘ (sylowTwoPowBaseMulEquiv n).symm) ∈
      TauCeti.irreducibleConstituents ℂ
        ((sylowTwoPowBaseSubgroup n).resFDRep (TauCeti.spechtModuleℂ lam)).character := by
    have h := comp_mem_irreducibleConstituents_mulEquiv_iff (sylowTwoPowBaseMulEquiv n)
      ((sylowTwoPowBaseSubgroup n).resFDRep (TauCeti.spechtModuleℂ lam)).character
      (ψ ∘ (sylowTwoPowBaseMulEquiv n).symm)
    rwa [hψeq] at h
  rw [h1, mem_irreducibleConstituents_res_iff_exists_of_le
    (sylowTwoPowBaseSubgroup_le_sylowTwoPowSubgroup n)]
  constructor
  · rintro ⟨θ', hθ', hψθ'⟩
    let θ : TauCeti.PermutationWreathProduct
        (sylowTwoPowGroup n) (Multiplicative (ZMod 2)) (ZMod 2) → ℂ :=
      fun w ↦ θ' (sylowTwoPowMulEquiv (n + 1) (w : sylowTwoPowGroup (n + 1)))
    have hc : (θ ∘ (sylowTwoPowMulEquiv (n + 1)).symm) = θ' :=
      funext fun x ↦ congrArg θ' ((sylowTwoPowMulEquiv (n + 1)).apply_symm_apply x)
    refine ⟨θ, hc.symm ▸ hθ', (mem_irrLyingOver_iff).mpr ⟨comp_mem_irreducibleCharacters_of_mulEquiv
      (sylowTwoPowMulEquiv (n + 1) : TauCeti.PermutationWreathProduct (sylowTwoPowGroup n)
        (Multiplicative (ZMod 2)) (ZMod 2) ≃* sylowTwoPowSubgroup (n + 1))
      (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hθ'), ?_⟩⟩
    have hsub := (comp_mem_irreducibleConstituents_mulEquiv_iff (sylowTwoPowBaseMulEquiv n)
      (θ' ∘ Subgroup.inclusion (sylowTwoPowBaseSubgroup_le_sylowTwoPowSubgroup n))
      (ψ ∘ (sylowTwoPowBaseMulEquiv n).symm)).mpr hψθ'
    have hθeq : (θ' ∘ Subgroup.inclusion (sylowTwoPowBaseSubgroup_le_sylowTwoPowSubgroup n)) ∘
        sylowTwoPowBaseMulEquiv n = θ ∘ (baseSubgroupTwoPow n).subtype :=
      funext fun b ↦ congrArg θ' (hinc b)
    rwa [hψeq, hθeq] at hsub
  · rintro ⟨θ, hθ, hlie⟩
    refine ⟨θ ∘ (sylowTwoPowMulEquiv (n + 1)).symm, hθ, ?_⟩
    rw [← comp_mem_irreducibleConstituents_mulEquiv_iff (sylowTwoPowBaseMulEquiv n)]
    have hθeq : ((θ ∘ (sylowTwoPowMulEquiv (n + 1)).symm) ∘
        Subgroup.inclusion (sylowTwoPowBaseSubgroup_le_sylowTwoPowSubgroup n)) ∘
        sylowTwoPowBaseMulEquiv n = θ ∘ (baseSubgroupTwoPow n).subtype := funext fun b ↦ by
      simp only [Function.comp_apply, hinc b, Subgroup.coe_subtype]
      exact congrArg θ
        ((sylowTwoPowMulEquiv (n + 1)).symm_apply_apply (b.1 : sylowTwoPowGroup (n + 1)))
    rw [hψeq, hθeq]; exact (mem_irrLyingOver_iff.mp hlie).2

/-- Constituent bridge for induced characters on `sylowTwoPowSubgroup (n + 1)`. -/
theorem wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_iff {n : ℕ}
    [Fintype (sylowTwoPowSubgroup (n + 1))] [Fintype (sylowTwoPowSubgroup n)]
    (lam : (2 ^ (n + 1)).Partition) {φ₁ φ₂ : sylowTwoPowGroup n → ℂ}
    (hφ₁ : φ₁ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup n))
    (hφ₂ : φ₂ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup n)) (hne : φ₁ ≠ φ₂) :
    (wreathIndChar (G := sylowTwoPowGroup n) φ₁ φ₂ ∘ (sylowTwoPowMulEquiv (n + 1)).symm) ∈
        TauCeti.irreducibleConstituents ℂ
          ((sylowTwoPowSubgroup (n + 1)).resFDRep (TauCeti.spechtModuleℂ lam)).character ↔
      ∃ μ₁ μ₂ : (2 ^ n).Partition,
        TauCeti.littlewoodRichardsonCoeff μ₁ μ₂
            (Equiv.cast (congrArg Nat.Partition (by rw [pow_succ, mul_two])) lam) ≠ 0 ∧
          (φ₁ ∘ (sylowTwoPowMulEquiv n).symm) ∈ TauCeti.irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ₁)).character ∧
          (φ₂ ∘ (sylowTwoPowMulEquiv n).symm) ∈ TauCeti.irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ₂)).character := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := finite_permWreath (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
  let _ : Fintype (TauCeti.PermutationWreathProduct
      (sylowTwoPowGroup n) (Multiplicative (ZMod 2)) (ZMod 2)) := Fintype.ofFinite _
  let _ : Fintype (baseSubgroupTwoPow n) := Fintype.ofFinite _
  rw [← basePairChar_mem_irreducibleConstituents_base_iff lam hφ₁ hφ₂,
    mem_irreducibleConstituents_base_iff_exists_lyingOver lam]
  have hsingle := irrLyingOver_cyclicWreath_prime_eq_singleton 2 (G := sylowTwoPowGroup n)
    (φ := fun x : ZMod 2 ↦ if x = 0 then φ₁ else φ₂)
    (fun x ↦ by by_cases hx : x = 0 <;> simp [hx, hφ₁, hφ₂]) ⟨0, 1, by simpa using hne⟩
  have hbase_fn : (fun b : baseSubgroupTwoPow n ↦
      ∏ x : ZMod 2, (if x = 0 then φ₁ else φ₂) (b.1.left x)) =
      fun b : baseSubgroupTwoPow n ↦ φ₁ (b.1.left 0) * φ₂ (b.1.left 1) := funext fun b ↦ by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.prod_pair (by decide)]; simp [show (1 : ZMod 2) ≠ 0 by decide]
  rw [hbase_fn, ← wreathIndChar_eq_wreathPrimeIndChar (G := sylowTwoPowGroup n)] at hsingle
  simp only [hsingle, Set.mem_singleton_iff, exists_eq_right]

/-- Hook-partition refinement of `wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_iff`. -/
theorem wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_hook_iff {n : ℕ}
    [Fintype (sylowTwoPowSubgroup (n + 1))] [Fintype (sylowTwoPowSubgroup n)]
    {lam : (2 ^ (n + 1)).Partition} (hlam : lam ∈ hookPartitions (2 ^ (n + 1)))
    {φ₁ φ₂ : sylowTwoPowGroup n → ℂ}
    (hφ₁ : φ₁ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup n))
    (hφ₂ : φ₂ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup n)) (hne : φ₁ ≠ φ₂) :
    (wreathIndChar (G := sylowTwoPowGroup n) φ₁ φ₂ ∘ (sylowTwoPowMulEquiv (n + 1)).symm) ∈
        TauCeti.irreducibleConstituents ℂ
          ((sylowTwoPowSubgroup (n + 1)).resFDRep (TauCeti.spechtModuleℂ lam)).character ↔
      ∃ μ₁ ∈ hookPartitions (2 ^ n), ∃ μ₂ ∈ hookPartitions (2 ^ n),
        TauCeti.littlewoodRichardsonCoeff μ₁ μ₂
            (Equiv.cast (congrArg Nat.Partition (by rw [pow_succ, mul_two])) lam) ≠ 0 ∧
          (φ₁ ∘ (sylowTwoPowMulEquiv n).symm) ∈ TauCeti.irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ₁)).character ∧
          (φ₂ ∘ (sylowTwoPowMulEquiv n).symm) ∈ TauCeti.irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ₂)).character := by
  rw [wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_iff lam hφ₁ hφ₂ hne]
  have hlam' := (cast_mem_hookPartitions_iff (by rw [pow_succ, mul_two])).mpr hlam
  exact ⟨fun ⟨μ₁, μ₂, hlr, h1, h2⟩ ↦
      let ⟨hμ₁, hμ₂⟩ := mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero hlam' hlr
      ⟨μ₁, hμ₁, μ₂, hμ₂, hlr, h1, h2⟩,
    fun ⟨μ₁, _, μ₂, _, hlr, h1, h2⟩ ↦ ⟨μ₁, μ₂, hlr, h1, h2⟩⟩

/-- Constituent bridge for extended characters on `sylowTwoPowSubgroup (n + 1)`. -/
theorem exists_wreathExtendChar_mem_irreducibleConstituents_sylowTwoPow_iff {n : ℕ}
    [Fintype (sylowTwoPowSubgroup (n + 1))] [Fintype (sylowTwoPowSubgroup n)]
    (lam : (2 ^ (n + 1)).Partition) {φ : sylowTwoPowGroup n → ℂ}
    (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup n)) :
    (∃ α ∈ TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod 2)),
        (wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
            φ α ∘ (sylowTwoPowMulEquiv (n + 1)).symm) ∈
          TauCeti.irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup (n + 1)).resFDRep (TauCeti.spechtModuleℂ lam)).character) ↔
      ∃ μ₁ μ₂ : (2 ^ n).Partition,
        TauCeti.littlewoodRichardsonCoeff μ₁ μ₂
            (Equiv.cast (congrArg Nat.Partition (by rw [pow_succ, mul_two])) lam) ≠ 0 ∧
          (φ ∘ (sylowTwoPowMulEquiv n).symm) ∈ TauCeti.irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ₁)).character ∧
          (φ ∘ (sylowTwoPowMulEquiv n).symm) ∈ TauCeti.irreducibleConstituents ℂ
            ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ₂)).character := by
  let _ := finite_permWreath (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
  let _ : Fintype (TauCeti.PermutationWreathProduct
      (sylowTwoPowGroup n) (Multiplicative (ZMod 2)) (ZMod 2)) := Fintype.ofFinite _
  let _ : Fintype (baseSubgroupTwoPow n) := Fintype.ofFinite _
  rw [← basePairChar_mem_irreducibleConstituents_base_iff lam hφ hφ,
    mem_irreducibleConstituents_base_iff_exists_lyingOver lam]
  have hgal := gallagher_wreathExtendChar (G := sylowTwoPowGroup n)
    (H := Multiplicative (ZMod 2)) (X := ZMod 2) hφ
  have hbase_fn : (fun b : baseSubgroupTwoPow n ↦
      ∏ x : ZMod 2, φ (TauCeti.PermutationWreathProduct.baseMulEquiv b x)) =
      fun b : baseSubgroupTwoPow n ↦ φ (b.1.left 0) * φ (b.1.left 1) := funext fun b ↦ by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.prod_pair (by decide)]; rfl
  have hlie : irrLyingOver (baseSubgroupTwoPow n)
      (fun b : baseSubgroupTwoPow n ↦ φ (b.1.left 0) * φ (b.1.left 1)) =
      (fun α ↦ wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2))
        (X := ZMod 2) φ α) '' TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod 2)) := by
    rw [← hbase_fn]; exact hgal
  rw [hlie]
  exact ⟨fun ⟨α, hα, hmem⟩ ↦ ⟨_, hmem, ⟨α, hα, rfl⟩⟩,
    fun ⟨_, hmem, ⟨α, hα, hαeq⟩⟩ ↦ by subst hαeq; exact ⟨α, hα, hmem⟩⟩

/-- Hook-partition refinement for `wreathExtendChar` constituents in $\chi^\lambda\downarrow$. -/
theorem exists_hook_lr_of_wreathExtendChar_mem_irreducibleConstituents_sylowTwoPow {n : ℕ}
    [Fintype (sylowTwoPowSubgroup (n + 1))] [Fintype (sylowTwoPowSubgroup n)]
    {lam : (2 ^ (n + 1)).Partition} (hlam : lam ∈ hookPartitions (2 ^ (n + 1)))
    {φ : sylowTwoPowGroup n → ℂ} {α : Multiplicative (ZMod 2) → ℂ}
    (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup n))
    (hα : α ∈ TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod 2)))
    (hmem : (wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
        φ α ∘ (sylowTwoPowMulEquiv (n + 1)).symm) ∈ TauCeti.irreducibleConstituents ℂ
          ((sylowTwoPowSubgroup (n + 1)).resFDRep (TauCeti.spechtModuleℂ lam)).character) :
    ∃ μ₁ ∈ hookPartitions (2 ^ n), ∃ μ₂ ∈ hookPartitions (2 ^ n),
      TauCeti.littlewoodRichardsonCoeff μ₁ μ₂
          (Equiv.cast (congrArg Nat.Partition (by rw [pow_succ, mul_two])) lam) ≠ 0 ∧
        (φ ∘ (sylowTwoPowMulEquiv n).symm) ∈ TauCeti.irreducibleConstituents ℂ
          ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ₁)).character ∧
        (φ ∘ (sylowTwoPowMulEquiv n).symm) ∈ TauCeti.irreducibleConstituents ℂ
          ((sylowTwoPowSubgroup n).resFDRep (TauCeti.spechtModuleℂ μ₂)).character := by
  obtain ⟨μ₁, μ₂, hlr, h1, h2⟩ :=
    (exists_wreathExtendChar_mem_irreducibleConstituents_sylowTwoPow_iff lam hφ).mp ⟨α, hα, hmem⟩
  have hlam' := (cast_mem_hookPartitions_iff (by rw [pow_succ, mul_two])).mpr hlam
  obtain ⟨hμ₁, hμ₂⟩ := mem_hookPartitions_of_littlewoodRichardsonCoeff_ne_zero hlam' hlr
  exact ⟨μ₁, hμ₁, μ₂, hμ₂, hlr, h1, h2⟩

/-! ### Section 3: Maximal Character-Degree Exponents $\alpha_{2^t}$ and $\alpha_n$ -/

/-- The maximal binary exponent $\alpha_{2^t}$ of irreducible character degrees of $P_{2^t}$. -/
def alphaTwoPow : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | t + 3 => 2 ^ (t + 1) + 2 ^ t - 1

/-- Value `alphaTwoPow 0 = 0`. -/ @[simp] theorem alphaTwoPow_zero : alphaTwoPow 0 = 0 := rfl
/-- Value `alphaTwoPow 1 = 0`. -/ @[simp] theorem alphaTwoPow_one : alphaTwoPow 1 = 0 := rfl
/-- Value `alphaTwoPow 2 = 1`. -/ @[simp] theorem alphaTwoPow_two : alphaTwoPow 2 = 1 := rfl
/-- Value `alphaTwoPow 3 = 2`. -/ @[simp] theorem alphaTwoPow_three : alphaTwoPow 3 = 2 := rfl
/-- Value `alphaTwoPow 4 = 5`. -/ theorem alphaTwoPow_four : alphaTwoPow 4 = 5 := rfl
/-- Value `alphaTwoPow 5 = 11`. -/ theorem alphaTwoPow_five : alphaTwoPow 5 = 11 := rfl
/-- Value `alphaTwoPow 6 = 23`. -/ theorem alphaTwoPow_six : alphaTwoPow 6 = 23 := rfl

/-- Closed form $\alpha_{2^t} = 2^{t - 2} + 2^{t - 3} - 1$ for $t \ge 3$. -/
theorem alphaTwoPow_eq_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    alphaTwoPow t = 2 ^ (t - 2) + 2 ^ (t - 3) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; simp [alphaTwoPow]

/-- Recurrence $\alpha_{2^{t + 1}} = 2 \alpha_{2^t} + 1$ for $t \ge 3$. -/
theorem alphaTwoPow_succ_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    alphaTwoPow (t + 1) = 2 * alphaTwoPow t + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have := Nat.one_le_two_pow (n := k)
  change 2 ^ (k + 2) + 2 ^ (k + 1) - 1 = 2 * (2 ^ (k + 1) + 2 ^ k - 1) + 1
  rw [pow_succ, pow_succ]; omega

/-- The maximal binary exponent $\alpha_n = \sum_{i=1}^r \alpha_{2^{n_i}}$ of $P_n$. -/
def alphaNat (n : ℕ) : ℕ :=
  ∑ i : Fin (binaryExponents n).length, alphaTwoPow ((binaryExponents n).get i)

/-- Defining equation for `alphaNat`. -/
theorem alphaNat_def (n : ℕ) :
    alphaNat n = ∑ i : Fin (binaryExponents n).length, alphaTwoPow ((binaryExponents n).get i) :=
  rfl

/-- Value `alphaNat 0 = 0`. -/ @[simp] theorem alphaNat_zero : alphaNat 0 = 0 := by
  simp [alphaNat_def]
/-- Value `alphaNat 1 = 0`. -/ @[simp] theorem alphaNat_one : alphaNat 1 = 0 := by
  simp [alphaNat_def]
/-- Value `alphaNat (2 ^ t) = alphaTwoPow t`. -/
@[simp] theorem alphaNat_twoPow (t : ℕ) : alphaNat (2 ^ t) = alphaTwoPow t := by
  simp [alphaNat_def]

/-- For strictly decreasing $k$ with $\sum_i 2^{k_i} = n$, $\alpha_n = \sum_i \alpha_{2^{k_i}}$. -/
theorem alphaNat_eq_sum_of_strictAnti {n r : ℕ} {k : Fin r → ℕ} (hk : StrictAnti k)
    (hsum : ∑ i, 2 ^ k i = n) : alphaNat n = ∑ i, alphaTwoPow (k i) := by
  have hlist : List.ofFn k = binaryExponents n := binaryExponents_eq_iff.mpr ⟨hk, hsum⟩
  have hr : r = (binaryExponents n).length := by
    simpa [List.length_ofFn] using congrArg List.length hlist
  subst hr; rw [alphaNat_def]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg alphaTwoPow ?_
  have hi : (List.ofFn k)[i.1] = (binaryExponents n)[i.1] := by simp [hlist]
  simpa using hi.symm

/-! ### Section 4: Character Degrees of $P_n$ and Maximal-Degree Multiplicity -/

private theorem wreathIndChar_sylowTwoPow_apply_one {n : ℕ} {f : sylowTwoPowGroup (n + 1) → ℂ}
    {φ₁ φ₂ : sylowTwoPowGroup n → ℂ} (h : f = wreathIndChar (G := sylowTwoPowGroup n) φ₁ φ₂) :
    f 1 = 2 * φ₁ 1 * φ₂ 1 :=
  (congrFun h (1 : sylowTwoPowGroup (n + 1))).trans
    (wreathIndChar_one (G := sylowTwoPowGroup n) _ _)

private theorem wreathExtendChar_sylowTwoPow_apply_one {n : ℕ} {f : sylowTwoPowGroup (n + 1) → ℂ}
    {φ : sylowTwoPowGroup n → ℂ} {α : Multiplicative (ZMod 2) → ℂ}
    (hα : α ∈ TauCeti.irreducibleCharacters ℂ (Multiplicative (ZMod 2)))
    (h : f = wreathExtendChar (G := sylowTwoPowGroup n) (H := Multiplicative (ZMod 2)) (X := ZMod 2)
      φ α) : f 1 = φ 1 ^ 2 :=
  (congrFun h (1 : sylowTwoPowGroup (n + 1))).trans
    (wreathExtendChar_one_zmodTwo (G := sylowTwoPowGroup n) φ hα)

private theorem finite_irreducibleCharacters_deg {G : Type*} [Group G] [Finite G] (d : ℂ) :
    Finite {θ ∈ TauCeti.irreducibleCharacters ℂ G | θ 1 = d} :=
  Set.Finite.to_subtype ((Set.toFinite (TauCeti.irreducibleCharacters ℂ G)).subset fun _ h ↦ h.1)

private theorem exists_three_distinct_of_three_le_natCard {α : Type*} [Finite α]
    (h : 3 ≤ Nat.card α) : ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  let _ : Fintype α := Fintype.ofFinite α; rw [Nat.card_eq_fintype_card] at h
  obtain ⟨a, -, b, -, c, -, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (show 2 < (Finset.univ : Finset α).card by rw [Finset.card_univ]; omega)
  exact ⟨a, b, c, hab, hac, hbc⟩

/-- The unique complex irreducible character of `sylowTwoPowGroup 0` is `1`. -/
theorem mem_irreducibleCharacters_sylowTwoPowGroup_zero_iff
    {χ : sylowTwoPowGroup 0 → ℂ} :
    χ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup 0) ↔ χ = 1 := by
  refine ⟨fun hχ ↦ ?_, fun h ↦ h ▸ (one_mem_linearCharacters _).1⟩
  have h1 : χ 1 = 1 := by
    let _ : Invertible (Nat.card (sylowTwoPowGroup 0) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    obtain ⟨i, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ hχ
    have hsq := TauCeti.sum_characterDegree_sq_eq_card ℂ (G := sylowTwoPowGroup 0)
    rw [natCard_sylowTwoPowGroup 0] at hsq
    have hpos := TauCeti.characterDegree_pos ℂ i
    have hle := Finset.single_le_sum (f := fun j ↦ TauCeti.characterDegree ℂ j ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hdeg : TauCeti.characterDegree ℂ i = 1 := by norm_num at hsq; nlinarith
    rw [TauCeti.irreducibleCharacter_one, hdeg, Nat.cast_one]
  obtain ⟨seq, rfl⟩ := mem_linearCharacters_sylowTwoPowGroup_iff.mp ⟨hχ, h1⟩; rfl

/-- Classification of $\mathrm{Irr}(W_{2, 1})$. -/
theorem mem_irreducibleCharacters_sylowTwoPowGroup_one_iff
    {χ : sylowTwoPowGroup 1 → ℂ} :
    χ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup 1) ↔
      χ = wreathLinearCharGroup 1 (fun _ ↦ 0) ∨ χ = wreathLinearCharGroup 1 (fun _ ↦ 1) := by
  refine ⟨fun hχ ↦ ?_, fun h ↦ h.elim (fun hr ↦ hr ▸ wreathLinearCharGroup_mem_irreducibleCharacters
      1 _) (fun hr ↦ hr ▸ wreathLinearCharGroup_mem_irreducibleCharacters 1 _)⟩
  have hχ' : (χ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup 0)
      (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈ _ := hχ
  rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := sylowTwoPowGroup 0)).mp hχ' with
    ⟨φ, hφ, α, hα, heq⟩ | ⟨φ₁, hφ₁, φ₂, hφ₂, hne, _⟩
  · have hφ1 : φ = 1 := mem_irreducibleCharacters_sylowTwoPowGroup_zero_iff.mp hφ
    rcases mem_irreducibleCharacters_zmodTwo_iff.mp hα with rfl | rfl
    · left; rw [heq, hφ1]; rfl
    · right; rw [heq, hφ1]; rfl
  · exact absurd ((mem_irreducibleCharacters_sylowTwoPowGroup_zero_iff.mp hφ₁).trans
      (mem_irreducibleCharacters_sylowTwoPowGroup_zero_iff.mp hφ₂).symm) hne

/-- The unique irreducible character of degree $2$ of `sylowTwoPowGroup 2` ($P_4$). -/
noncomputable def sylowFourDegTwoCharGroup : sylowTwoPowGroup 2 → ℂ :=
  wreathIndChar (G := sylowTwoPowGroup 1)
    (wreathLinearCharGroup 1 (fun _ ↦ 0)) (wreathLinearCharGroup 1 (fun _ ↦ 1))

/-- Transport of `sylowFourDegTwoCharGroup` to `sylowTwoPowSubgroup 2`. -/
noncomputable def sylowFourDegTwoChar : sylowTwoPowSubgroup 2 → ℂ :=
  sylowFourDegTwoCharGroup ∘ (sylowTwoPowMulEquiv 2).symm

/-- `sylowFourDegTwoCharGroup` is an irreducible character of `sylowTwoPowGroup 2`. -/
theorem sylowFourDegTwoCharGroup_mem_irreducibleCharacters :
    sylowFourDegTwoCharGroup ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup 2) :=
  wreathIndChar_mem_irreducibleCharacters (G := sylowTwoPowGroup 1)
    (wreathLinearCharGroup_mem_irreducibleCharacters 1 _)
    (wreathLinearCharGroup_mem_irreducibleCharacters 1 _) fun h ↦
      (by decide : (0 : ZMod 2) ≠ 1) (congrFun (wreathLinearCharGroup_injective 1 h) 0)

/-- Evaluation of `sylowFourDegTwoCharGroup` at `1` equals `2`. -/
@[simp]
theorem sylowFourDegTwoCharGroup_apply_one : sylowFourDegTwoCharGroup 1 = 2 := by
  rw [wreathIndChar_sylowTwoPow_apply_one (n := 1) (f := sylowFourDegTwoCharGroup) rfl,
    wreathLinearCharGroup_apply_one, wreathLinearCharGroup_apply_one]; ring

/-- Every irreducible character of `sylowTwoPowGroup 2` of degree $2$ equals
`sylowFourDegTwoCharGroup`. -/
theorem eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two {φ : sylowTwoPowGroup 2 → ℂ}
    (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup 2)) (hdeg : φ 1 = 2) :
    φ = sylowFourDegTwoCharGroup := by
  have hφ' : (φ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup 1)
      (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈ _ := hφ
  rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := sylowTwoPowGroup 1)).mp hφ' with
    ⟨ψ, hψ, α, hα, heq⟩ | ⟨ψ₁, hψ₁, ψ₂, hψ₂, hne, heq⟩
  · have hψ1 : ψ 1 = 1 := by
      rcases mem_irreducibleCharacters_sylowTwoPowGroup_one_iff.mp hψ with rfl | rfl <;>
        exact wreathLinearCharGroup_apply_one 1 _
    have h1 : φ 1 = 1 := by rw [wreathExtendChar_sylowTwoPow_apply_one hα heq, hψ1, one_pow]
    norm_num [h1] at hdeg
  · rcases mem_irreducibleCharacters_sylowTwoPowGroup_one_iff.mp hψ₁ with rfl | rfl <;>
      rcases mem_irreducibleCharacters_sylowTwoPowGroup_one_iff.mp hψ₂ with rfl | rfl
    · exact absurd rfl hne
    · exact heq
    · rw [heq]; exact wreathIndChar_symm (G := sylowTwoPowGroup 1)
        (wreathLinearCharGroup_mem_irreducibleCharacters 1 _)
        (wreathLinearCharGroup_mem_irreducibleCharacters 1 _)
    · exact absurd rfl hne

/-- `sylowTwoPowGroup 2` ($P_4$) admits a unique irreducible character of degree $2$. -/
theorem existsUnique_degTwo_sylowTwoPowGroup_two :
    ∃! φ : sylowTwoPowGroup 2 → ℂ,
      φ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup 2) ∧ φ 1 = 2 :=
  ⟨sylowFourDegTwoCharGroup,
    ⟨sylowFourDegTwoCharGroup_mem_irreducibleCharacters, sylowFourDegTwoCharGroup_apply_one⟩,
    fun _ ⟨hφ, h2⟩ ↦ eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two hφ h2⟩

/-- Every Sylow $2$-subgroup of $\mathfrak{S}_4$ admits a unique irreducible character of
degree $2$. -/
theorem existsUnique_degTwo_sylowTwo_four (P : Sylow 2 (Equiv.Perm (Fin 4))) :
    ∃! φ : P.toSubgroup → ℂ, φ ∈ TauCeti.irreducibleCharacters ℂ P.toSubgroup ∧ φ 1 = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, e₁, -, -⟩ := exists_conj_mulEquiv_sylow P (sylowTwoPow 2)
  let e : P.toSubgroup ≃* sylowTwoPowGroup 2 := e₁.trans (sylowTwoPowMulEquiv 2).symm
  refine ⟨sylowFourDegTwoCharGroup ∘ e,
    ⟨comp_mem_irreducibleCharacters_of_mulEquiv e
      sylowFourDegTwoCharGroup_mem_irreducibleCharacters, by simp⟩,
    fun φ ⟨hφ, h2⟩ ↦ funext fun x ↦ ?_⟩
  have hcomp := eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two
    (comp_mem_irreducibleCharacters_of_mulEquiv e.symm hφ) (by simpa using h2)
  simpa [Function.comp_apply] using congrFun hcomp (e x)

private theorem deg_eq_one_or_two_of_mem_sylowTwoPowGroup_two {φ : sylowTwoPowGroup 2 → ℂ}
    (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup 2)) : φ 1 = 1 ∨ φ 1 = 2 := by
  have hφ' : (φ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup 1)
      (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈ _ := hφ
  have hone : ∀ {ψ : sylowTwoPowGroup 1 → ℂ},
      ψ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup 1) → ψ 1 = 1 := fun hψ ↦ by
    rcases mem_irreducibleCharacters_sylowTwoPowGroup_one_iff.mp hψ with rfl | rfl <;>
      exact wreathLinearCharGroup_apply_one 1 _
  rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := sylowTwoPowGroup 1)).mp hφ' with
    ⟨ψ, hψ, α, hα, heq⟩ | ⟨ψ₁, hψ₁, ψ₂, hψ₂, -, heq⟩
  · left; rw [wreathExtendChar_sylowTwoPow_apply_one hα heq, hone hψ, one_pow]
  · right; rw [wreathIndChar_sylowTwoPow_apply_one heq, hone hψ₁, hone hψ₂]; ring

private theorem characterDegrees_sylowTwoPowGroup_three :
    characterDegrees (sylowTwoPowGroup 3) = {d : ℕ | ∃ j ≤ alphaTwoPow 3, d = 2 ^ j} ∧
      3 ≤ Nat.card {θ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup 3) |
        θ 1 = (2 ^ alphaTwoPow 3 : ℂ)} := by
  let L : Fin 3 → sylowTwoPowGroup 2 → ℂ :=
    fun m ↦ wreathLinearCharGroup 2 (![![0, 0], ![0, 1], ![1, 0]] m)
  have hL_inj : Function.Injective L := fun a b hab ↦ by
    have hseq := wreathLinearCharGroup_injective 2 hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd (congrFun hseq 0) (by decide)
            | exact absurd (congrFun hseq 1) (by decide)
  have hL_ne : ∀ m : Fin 3, L m ≠ sylowFourDegTwoCharGroup := fun m heq ↦ by
    have h1 := congrFun heq 1
    simp only [L, wreathLinearCharGroup_apply_one, sylowFourDegTwoCharGroup_apply_one] at h1
    norm_num at h1
  let f : Fin 3 → {θ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup 3) |
      θ 1 = (2 ^ alphaTwoPow 3 : ℂ)} :=
    fun m ↦ ⟨wreathIndChar (G := sylowTwoPowGroup 2) (L m) sylowFourDegTwoCharGroup,
      wreathIndChar_mem_irreducibleCharacters (G := sylowTwoPowGroup 2)
        (wreathLinearCharGroup_mem_irreducibleCharacters 2 _)
        sylowFourDegTwoCharGroup_mem_irreducibleCharacters (hL_ne m), by
        rw [wreathIndChar_sylowTwoPow_apply_one (n := 2) rfl, sylowFourDegTwoCharGroup_apply_one,
          alphaTwoPow_three]; simp only [L, wreathLinearCharGroup_apply_one]; norm_num⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    rcases (wreathIndChar_eq_iff (G := sylowTwoPowGroup 2)
      (wreathLinearCharGroup_mem_irreducibleCharacters 2 _)
      sylowFourDegTwoCharGroup_mem_irreducibleCharacters
      (wreathLinearCharGroup_mem_irreducibleCharacters 2 _)
      sylowFourDegTwoCharGroup_mem_irreducibleCharacters).mp (congrArg Subtype.val hab) with
      ⟨h, _⟩ | ⟨h, _⟩
    · exact hL_inj h
    · exact absurd h (hL_ne a)
  have _ := finite_irreducibleCharacters_deg (G := sylowTwoPowGroup 3) (2 ^ alphaTwoPow 3 : ℂ)
  refine ⟨?_, by simpa using Nat.card_le_card_of_injective f hf_inj⟩
  ext d; simp only [mem_characterDegrees_iff, Set.mem_ofPred_eq, alphaTwoPow_three]
  constructor
  · rintro ⟨θ, hθ, hd⟩
    have hθ' : (θ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup 2)
        (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈ _ := hθ
    rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := sylowTwoPowGroup 2)).mp hθ' with
      ⟨φ, hφ, α, hα, heq⟩ | ⟨φ₁, hφ₁, φ₂, hφ₂, hne, heq⟩
    · rw [wreathExtendChar_sylowTwoPow_apply_one hα heq] at hd
      rcases deg_eq_one_or_two_of_mem_sylowTwoPowGroup_two hφ with h1 | h2
      · exact ⟨0, by omega, by rw [h1, one_pow] at hd; exact_mod_cast hd.symm⟩
      · exact ⟨2, le_rfl, by rw [h2] at hd; norm_num at hd; exact_mod_cast hd.symm⟩
    · rw [wreathIndChar_sylowTwoPow_apply_one heq] at hd
      rcases deg_eq_one_or_two_of_mem_sylowTwoPowGroup_two hφ₁ with h1 | h1 <;>
        rcases deg_eq_one_or_two_of_mem_sylowTwoPowGroup_two hφ₂ with h2 | h2
      · exact ⟨1, by omega, by rw [h1, h2] at hd; norm_num at hd; exact_mod_cast hd.symm⟩
      · exact ⟨2, le_rfl, by rw [h1, h2] at hd; norm_num at hd; exact_mod_cast hd.symm⟩
      · exact ⟨2, le_rfl, by rw [h1, h2] at hd; norm_num at hd; exact_mod_cast hd.symm⟩
      · exact absurd ((eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two hφ₁ h1).trans
          (eq_sylowFourDegTwoCharGroup_of_apply_one_eq_two hφ₂ h2).symm) hne
  · rintro ⟨j, hj, rfl⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact one_mem_characterDegrees _
    · refine ⟨wreathIndChar (G := sylowTwoPowGroup 2) (L 0) (L 1),
        wreathIndChar_mem_irreducibleCharacters (G := sylowTwoPowGroup 2)
          (wreathLinearCharGroup_mem_irreducibleCharacters 2 _)
          (wreathLinearCharGroup_mem_irreducibleCharacters 2 _)
          (fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hL_inj h)), ?_⟩
      rw [wreathIndChar_sylowTwoPow_apply_one (n := 2) rfl]
      simp only [L, wreathLinearCharGroup_apply_one]; norm_num
    · exact ⟨(f 0).1, (f 0).2.1, (f 0).2.2.trans (by rw [alphaTwoPow_three]; norm_num)⟩

private theorem three_le_maxDegree_sylowTwoPowGroup_succ {t : ℕ} (ht : 3 ≤ t)
    (hcard : 3 ≤ Nat.card {θ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup t) |
      θ 1 = (2 ^ alphaTwoPow t : ℂ)}) :
    3 ≤ Nat.card {θ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup (t + 1)) |
      θ 1 = (2 ^ alphaTwoPow (t + 1) : ℂ)} := by
  have _ := finite_irreducibleCharacters_deg (G := sylowTwoPowGroup t) (2 ^ alphaTwoPow t : ℂ)
  have _ := finite_irreducibleCharacters_deg (G := sylowTwoPowGroup (t + 1))
    (2 ^ alphaTwoPow (t + 1) : ℂ)
  have hα := alphaTwoPow_succ_of_three_le ht
  obtain ⟨ψ₀, ψ₁, ψ₂, h01, h02, h12⟩ := exists_three_distinct_of_three_le_natCard hcard
  have h01' : ψ₀.1 ≠ ψ₁.1 := fun h ↦ h01 (Subtype.ext h)
  have h02' : ψ₀.1 ≠ ψ₂.1 := fun h ↦ h02 (Subtype.ext h)
  have h12' : ψ₁.1 ≠ ψ₂.1 := fun h ↦ h12 (Subtype.ext h)
  have hdeg : ∀ {a b : sylowTwoPowGroup t → ℂ},
      a 1 = (2 ^ alphaTwoPow t : ℂ) → b 1 = (2 ^ alphaTwoPow t : ℂ) →
      (wreathIndChar (G := sylowTwoPowGroup t) a b : sylowTwoPowGroup (t + 1) → ℂ) 1 =
        (2 ^ alphaTwoPow (t + 1) : ℂ) := fun {a b} ha hb ↦ by
    let f₀ : sylowTwoPowGroup (t + 1) → ℂ := wreathIndChar (G := sylowTwoPowGroup t) a b
    change f₀ 1 = _
    rw [wreathIndChar_sylowTwoPow_apply_one (n := t) (f := f₀) rfl, ha, hb, hα,
      show 2 * alphaTwoPow t + 1 = alphaTwoPow t + alphaTwoPow t + 1 by omega, pow_succ, pow_add]
    ring
  let g : Fin 3 → {θ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup (t + 1)) |
      θ 1 = (2 ^ alphaTwoPow (t + 1) : ℂ)}
    | ⟨0, _⟩ => ⟨wreathIndChar (G := sylowTwoPowGroup t) ψ₀.1 ψ₁.1,
        wreathIndChar_mem_irreducibleCharacters (G := sylowTwoPowGroup t) ψ₀.2.1 ψ₁.2.1 h01',
        hdeg ψ₀.2.2 ψ₁.2.2⟩
    | ⟨1, _⟩ => ⟨wreathIndChar (G := sylowTwoPowGroup t) ψ₁.1 ψ₂.1,
        wreathIndChar_mem_irreducibleCharacters (G := sylowTwoPowGroup t) ψ₁.2.1 ψ₂.2.1 h12',
        hdeg ψ₁.2.2 ψ₂.2.2⟩
    | ⟨2, _⟩ => ⟨wreathIndChar (G := sylowTwoPowGroup t) ψ₀.1 ψ₂.1,
        wreathIndChar_mem_irreducibleCharacters (G := sylowTwoPowGroup t) ψ₀.2.1 ψ₂.2.1 h02',
        hdeg ψ₀.2.2 ψ₂.2.2⟩
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hval := congrArg Subtype.val hab
    have hne01 : wreathIndChar (G := sylowTwoPowGroup t) ψ₀.1 ψ₁.1 ≠
        wreathIndChar (G := sylowTwoPowGroup t) ψ₁.1 ψ₂.1 := fun h ↦ by
      rcases (wreathIndChar_eq_iff (G := sylowTwoPowGroup t) ψ₀.2.1 ψ₁.2.1 ψ₁.2.1 ψ₂.2.1).mp h
        with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact h01' h'; exact h02' h']
    have hne02 : wreathIndChar (G := sylowTwoPowGroup t) ψ₀.1 ψ₁.1 ≠
        wreathIndChar (G := sylowTwoPowGroup t) ψ₀.1 ψ₂.1 := fun h ↦ by
      rcases (wreathIndChar_eq_iff (G := sylowTwoPowGroup t) ψ₀.2.1 ψ₁.2.1 ψ₀.2.1 ψ₂.2.1).mp h
        with ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact h12' h'; exact h02' h']
    have hne12 : wreathIndChar (G := sylowTwoPowGroup t) ψ₁.1 ψ₂.1 ≠
        wreathIndChar (G := sylowTwoPowGroup t) ψ₀.1 ψ₂.1 := fun h ↦ by
      rcases (wreathIndChar_eq_iff (G := sylowTwoPowGroup t) ψ₁.2.1 ψ₂.2.1 ψ₀.2.1 ψ₂.2.1).mp h
        with ⟨h', _⟩ | ⟨_, h'⟩ <;> [exact h01' h'.symm; exact h02' h'.symm]
    fin_cases a <;> fin_cases b <;> dsimp only [g] at hval <;>
      first | rfl | exact absurd hval hne01 | exact absurd hval hne02
            | exact absurd hval hne12 | exact absurd hval.symm hne01
            | exact absurd hval.symm hne02 | exact absurd hval.symm hne12
  simpa using Nat.card_le_card_of_injective g hg_inj

private theorem characterDegrees_sylowTwoPowGroup_succ {t : ℕ} (ht : 3 ≤ t)
    (ih_cd : characterDegrees (sylowTwoPowGroup t) = {d : ℕ | ∃ j ≤ alphaTwoPow t, d = 2 ^ j})
    (hcard_succ : 3 ≤ Nat.card {θ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup (t + 1)) |
      θ 1 = (2 ^ alphaTwoPow (t + 1) : ℂ)}) :
    characterDegrees (sylowTwoPowGroup (t + 1)) =
      {d : ℕ | ∃ j ≤ alphaTwoPow (t + 1), d = 2 ^ j} := by
  have hα := alphaTwoPow_succ_of_three_le ht
  ext d; simp only [mem_characterDegrees_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, hθ, hd⟩
    have hθ' : (θ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup t)
        (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈ _ := hθ
    rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := sylowTwoPowGroup t)).mp hθ' with
      ⟨φ, hφ, α, hα', heq⟩ | ⟨φ₁, hφ₁, φ₂, hφ₂, -, heq⟩
    · obtain ⟨c, _, hc⟩ := exists_pos_degree_of_mem_irreducibleCharacters hφ
      obtain ⟨a, ha, rfl⟩ : c ∈ {d : ℕ | ∃ j ≤ alphaTwoPow t, d = 2 ^ j} := ih_cd ▸ ⟨φ, hφ, hc⟩
      rw [wreathExtendChar_sylowTwoPow_apply_one hα' heq, hc] at hd
      refine ⟨2 * a, by omega, Nat.cast_injective (R := ℂ) ?_⟩
      rw [← hd]; push_cast; rw [pow_mul']
    · obtain ⟨c₁, _, hc₁⟩ := exists_pos_degree_of_mem_irreducibleCharacters hφ₁
      obtain ⟨c₂, _, hc₂⟩ := exists_pos_degree_of_mem_irreducibleCharacters hφ₂
      obtain ⟨a, ha, rfl⟩ : c₁ ∈ {d : ℕ | ∃ j ≤ alphaTwoPow t, d = 2 ^ j} :=
        ih_cd ▸ ⟨φ₁, hφ₁, hc₁⟩
      obtain ⟨b, hb, rfl⟩ : c₂ ∈ {d : ℕ | ∃ j ≤ alphaTwoPow t, d = 2 ^ j} :=
        ih_cd ▸ ⟨φ₂, hφ₂, hc₂⟩
      rw [wreathIndChar_sylowTwoPow_apply_one heq, hc₁, hc₂] at hd
      refine ⟨a + b + 1, by omega, Nat.cast_injective (R := ℂ) ?_⟩
      rw [← hd]; push_cast; rw [pow_succ, pow_add]; ring
  · rintro ⟨k, hk, rfl⟩
    by_cases hk_top : k = alphaTwoPow (t + 1)
    · subst hk_top
      have _ := finite_irreducibleCharacters_deg (G := sylowTwoPowGroup (t + 1))
        (2 ^ alphaTwoPow (t + 1) : ℂ)
      obtain ⟨ψ, -, -, -, -, -⟩ := exists_three_distinct_of_three_le_natCard hcard_succ
      exact ⟨ψ.1, ψ.2.1, by rw [ψ.2.2]; push_cast; rfl⟩
    · let q := k / 2; let r := k % 2
      rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
      · obtain ⟨φ, hφ, hφ1⟩ : 2 ^ q ∈ characterDegrees (sylowTwoPowGroup t) :=
          ih_cd ▸ ⟨q, by omega, rfl⟩
        refine ⟨wreathExtendChar (G := sylowTwoPowGroup t) (H := Multiplicative (ZMod 2))
            (X := ZMod 2) φ (phiTwo 0),
          wreathExtendChar_mem_irreducibleCharacters (G := sylowTwoPowGroup t)
            hφ (phiTwo_mem_irreducibleCharacters 0), ?_⟩
        rw [wreathExtendChar_sylowTwoPow_apply_one (n := t)
            (phiTwo_mem_irreducibleCharacters 0) rfl, hφ1, show k = 2 * q by omega]
        push_cast; rw [pow_mul']
      · by_cases hq0 : q = 0
        · have hk1 : k = 1 := by omega
          subst hk1
          have hne : wreathLinearCharGroup t (fun _ ↦ 0) ≠ wreathLinearCharGroup t (fun _ ↦ 1) :=
            fun h ↦ (by decide : (0 : ZMod 2) ≠ 1)
              (congrFun (wreathLinearCharGroup_injective t h) ⟨0, by omega⟩)
          refine ⟨wreathIndChar (G := sylowTwoPowGroup t) _ _,
            wreathIndChar_mem_irreducibleCharacters (G := sylowTwoPowGroup t)
              (wreathLinearCharGroup_mem_irreducibleCharacters t _)
              (wreathLinearCharGroup_mem_irreducibleCharacters t _) hne, ?_⟩
          rw [wreathIndChar_sylowTwoPow_apply_one (n := t) rfl, wreathLinearCharGroup_apply_one,
            wreathLinearCharGroup_apply_one]; norm_num
        · obtain ⟨φ₁, hφ₁, h1⟩ : 2 ^ (q - 1) ∈ characterDegrees (sylowTwoPowGroup t) :=
            ih_cd ▸ ⟨q - 1, by omega, rfl⟩
          obtain ⟨φ₂, hφ₂, h2⟩ : 2 ^ (q + 1) ∈ characterDegrees (sylowTwoPowGroup t) :=
            ih_cd ▸ ⟨q + 1, by omega, rfl⟩
          have hne : φ₁ ≠ φ₂ := fun h ↦ by
            have := Nat.pow_right_injective (by decide : 2 ≤ 2)
              (Nat.cast_injective (R := ℂ) (h1.symm.trans (h ▸ h2))); omega
          refine ⟨wreathIndChar (G := sylowTwoPowGroup t) φ₁ φ₂,
            wreathIndChar_mem_irreducibleCharacters (G := sylowTwoPowGroup t) hφ₁ hφ₂ hne, ?_⟩
          rw [wreathIndChar_sylowTwoPow_apply_one (n := t) rfl, h1, h2,
            show k = (q - 1) + (q + 1) + 1 by omega]
          push_cast; rw [pow_succ, pow_add]; ring

private theorem characterDegrees_and_maxCard_sylowTwoPowGroup :
    ∀ t : ℕ,
      characterDegrees (sylowTwoPowGroup t) = {d : ℕ | ∃ j ≤ alphaTwoPow t, d = 2 ^ j} ∧
        (3 ≤ t → 3 ≤ Nat.card {θ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup t) |
          θ 1 = (2 ^ alphaTwoPow t : ℂ)})
  | 0 => ⟨(by
      ext d; simp only [mem_characterDegrees_iff, Set.mem_ofPred_eq, alphaTwoPow_zero, Nat.le_zero]
      exact ⟨fun ⟨χ, hχ, hd⟩ ↦ ⟨0, rfl, by
          rw [mem_irreducibleCharacters_sylowTwoPowGroup_zero_iff.mp hχ, Pi.one_apply] at hd
          exact_mod_cast hd.symm⟩, fun ⟨_, rfl, hd⟩ ↦ hd ▸ one_mem_characterDegrees _⟩),
      fun h ↦ absurd h (by omega)⟩
  | 1 => ⟨(by
      ext d; simp only [mem_characterDegrees_iff, Set.mem_ofPred_eq, alphaTwoPow_one, Nat.le_zero]
      exact ⟨fun ⟨χ, hχ, hd⟩ ↦ ⟨0, rfl, by
          have h1 : χ 1 = 1 := by
            rcases mem_irreducibleCharacters_sylowTwoPowGroup_one_iff.mp hχ with rfl | rfl <;>
              exact wreathLinearCharGroup_apply_one 1 _
          rw [h1] at hd; exact_mod_cast hd.symm⟩,
        fun ⟨_, rfl, hd⟩ ↦ hd ▸ one_mem_characterDegrees _⟩),
      fun h ↦ absurd h (by omega)⟩
  | 2 => ⟨(by
      ext d; simp only [mem_characterDegrees_iff, Set.mem_ofPred_eq, alphaTwoPow_two]
      refine ⟨fun ⟨χ, hχ, hd⟩ ↦ ?_, fun ⟨j, hj, hd⟩ ↦ ?_⟩
      · rcases deg_eq_one_or_two_of_mem_sylowTwoPowGroup_two hχ with h1 | h2
        · exact ⟨0, by omega, by rw [h1] at hd; exact_mod_cast hd.symm⟩
        · exact ⟨1, le_rfl, by rw [h2] at hd; exact_mod_cast hd.symm⟩
      · subst hd; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact one_mem_characterDegrees _
        · exact ⟨sylowFourDegTwoCharGroup, sylowFourDegTwoCharGroup_mem_irreducibleCharacters,
            by norm_num⟩), fun h ↦ absurd h (by omega)⟩
  | 3 => ⟨characterDegrees_sylowTwoPowGroup_three.1, fun _ ↦
      characterDegrees_sylowTwoPowGroup_three.2⟩
  | t + 4 => by
      obtain ⟨ih_cd, ih_3⟩ := characterDegrees_and_maxCard_sylowTwoPowGroup (t + 3)
      have hcard :=
        three_le_maxDegree_sylowTwoPowGroup_succ (by omega : 3 ≤ t + 3) (ih_3 (by omega))
      exact ⟨characterDegrees_sylowTwoPowGroup_succ (by omega) ih_cd hcard, fun _ ↦ hcard⟩

/-- Character-degree set of the abstract Sylow $2$-subgroup `sylowTwoPowGroup t`. -/
theorem characterDegrees_sylowTwoPowGroup_eq (t : ℕ) :
    characterDegrees (sylowTwoPowGroup t) = {d : ℕ | ∃ j ≤ alphaTwoPow t, d = 2 ^ j} :=
  (characterDegrees_and_maxCard_sylowTwoPowGroup t).1

/-- For $t \ge 3$, `sylowTwoPowGroup t` has at least $3$ irreducible characters of degree
$2^{\alpha_{2^t}}$. -/
theorem three_le_card_maxDegree_sylowTwoPowGroup {t : ℕ} (ht : 3 ≤ t) :
    3 ≤ Nat.card {θ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup t) |
      θ 1 = (2 ^ alphaTwoPow t : ℂ)} :=
  (characterDegrees_and_maxCard_sylowTwoPowGroup t).2 ht

private theorem exists_le_sum_eq :
    ∀ {r : ℕ} (b : Fin r → ℕ) {j : ℕ}, j ≤ ∑ i, b i →
      ∃ c : Fin r → ℕ, (∀ i, c i ≤ b i) ∧ ∑ i, c i = j
  | 0, _, j, hj => ⟨Fin.elim0, fun i ↦ i.elim0, by simp at hj ⊢; omega⟩
  | r + 1, b, j, hj => by
      rw [Fin.sum_univ_succ] at hj
      obtain ⟨c', hc'le, hc'sum⟩ :=
        exists_le_sum_eq (fun i : Fin r ↦ b i.succ) (show j - min j (b 0) ≤ _ by omega)
      refine ⟨Fin.cons (min j (b 0)) c', fun i ↦ Fin.cases (min_le_right j (b 0)) hc'le i, ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hc'sum]; omega

private theorem sum_map_two_pow_le_seven :
    ∀ {L : List ℕ}, L.Pairwise (· > ·) → (∀ x ∈ L, x ≤ 2) → (L.map (2 ^ ·)).sum ≤ 7
  | [], _, _ => by decide
  | [a], _, h => by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (h a List.mem_cons_self); simp; omega
  | [a, b], hp, h => by
      rw [List.pairwise_cons] at hp
      have := h a List.mem_cons_self; have := hp.1 b List.mem_cons_self
      rcases (by omega : a = 1 ∧ b = 0 ∨ a = 2 ∧ b = 0 ∨ a = 2 ∧ b = 1) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | a :: b :: c :: rest, hp, h => by
      rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons] at hp
      have := h a List.mem_cons_self; have := hp.1 b List.mem_cons_self
      have := hp.2.1 c List.mem_cons_self
      cases rest with
      | nil => rcases (by omega : a = 2 ∧ b = 1 ∧ c = 0) with ⟨rfl, rfl, rfl⟩; decide
      | cons d _ => have := hp.2.2.1 d List.mem_cons_self; omega

private theorem exists_three_le_binaryExponents_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ∃ i₀ : Fin (binaryExponents n).length, 3 ≤ (binaryExponents n).get i₀ := by
  by_contra h; push Not at h
  have hle : ∀ x ∈ binaryExponents n, x ≤ 2 := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx; exact Nat.lt_succ_iff.mp (h i)
  have hsum : ((binaryExponents n).map (2 ^ ·)).sum = n :=
    ((eq_binaryExponents_iff (L := binaryExponents n) (n := n)).mp rfl).2
  have := sum_map_two_pow_le_seven (binaryExponents_sorted_gt n) hle; omega

private theorem natCard_irreducibleCharacters_deg_eq_of_mulEquiv {H₁ H₂ : Type*}
    [Group H₁] [Group H₂] (e : H₁ ≃* H₂) (d : ℂ) :
    Nat.card {θ ∈ TauCeti.irreducibleCharacters ℂ H₁ | θ 1 = d} =
      Nat.card {θ ∈ TauCeti.irreducibleCharacters ℂ H₂ | θ 1 = d} :=
  (Nat.card_congr
    { toFun := fun χ ↦ ⟨χ.1 ∘ e,
        comp_mem_irreducibleCharacters_of_mulEquiv e χ.2.1, by simpa using χ.2.2⟩
      invFun := fun ψ ↦ ⟨ψ.1 ∘ e.symm,
        comp_mem_irreducibleCharacters_of_mulEquiv e.symm ψ.2.1, by simpa using ψ.2.2⟩
      left_inv := fun χ ↦ Subtype.ext (funext fun x ↦ congrArg χ.1 (e.apply_symm_apply x))
      right_inv := fun ψ ↦ Subtype.ext (funext fun x ↦ congrArg ψ.1 (e.symm_apply_apply x)) }).symm

/-- Character-degree set of `binarySylowGroup n`. -/
theorem characterDegrees_binarySylowGroup_eq (n : ℕ) :
    characterDegrees (binarySylowGroup n) = {d : ℕ | ∃ j ≤ alphaNat n, d = 2 ^ j} := by
  ext d; rw [mem_characterDegrees_binarySylowGroup_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩
    choose j hj_le hj_eq using fun i : Fin (binaryExponents n).length ↦ by
      have hi := hf i; rw [characterDegrees_sylowTwoPowGroup_eq] at hi; exact hi
    refine ⟨∑ i, j i, Finset.sum_le_sum fun i _ ↦ hj_le i, ?_⟩
    rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ ↦ hj_eq i
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨c, hc_le, hc_sum⟩ := exists_le_sum_eq
      (fun i : Fin (binaryExponents n).length ↦ alphaTwoPow ((binaryExponents n).get i)) hj
    exact ⟨fun i ↦ 2 ^ c i,
      fun i ↦ (characterDegrees_sylowTwoPowGroup_eq _).symm ▸ ⟨c i, hc_le i, rfl⟩,
      by rw [Finset.prod_pow_eq_pow_sum, hc_sum]⟩

/-- For $n \ge 8$, `binarySylowGroup n` has at least $3$ irreducible characters of degree
$2^{\alpha_n}$. -/
theorem three_le_card_maxDegree_binarySylowGroup {n : ℕ} (hn : 8 ≤ n) :
    3 ≤ Nat.card {θ ∈ TauCeti.irreducibleCharacters ℂ (binarySylowGroup n) |
      θ 1 = (2 ^ alphaNat n : ℂ)} := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_three_le_binaryExponents_of_eight_le hn
  have _ := finite_irreducibleCharacters_deg (G := sylowTwoPowGroup ((binaryExponents n).get i₀))
    (2 ^ alphaTwoPow ((binaryExponents n).get i₀) : ℂ)
  have _ := finite_irreducibleCharacters_deg (G := binarySylowGroup n) (2 ^ alphaNat n : ℂ)
  obtain ⟨ψ₀, ψ₁, ψ₂, h01, h02, h12⟩ :=
    exists_three_distinct_of_three_le_natCard (three_le_card_maxDegree_sylowTwoPowGroup hi₀)
  choose φ hφ_irr hφ_deg using fun i : Fin (binaryExponents n).length ↦
    mem_characterDegrees_iff.mp (show 2 ^ alphaTwoPow ((binaryExponents n).get i) ∈
      characterDegrees _ by rw [characterDegrees_sylowTwoPowGroup_eq]; exact ⟨_, le_rfl, rfl⟩)
  let ψT : Fin 3 → {θ : sylowTwoPowGroup ((binaryExponents n).get i₀) → ℂ |
      θ ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup ((binaryExponents n).get i₀)) ∧
        θ 1 = (2 ^ alphaTwoPow ((binaryExponents n).get i₀) : ℂ)} := ![ψ₀, ψ₁, ψ₂]
  have hψT_inj : Function.Injective ψT := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12
            | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12
  let Φ : Fin 3 → ∀ i : Fin (binaryExponents n).length,
      sylowTwoPowGroup ((binaryExponents n).get i) → ℂ := fun m ↦ Function.update φ i₀ (ψT m).1
  have hΦ_irr : ∀ (m : Fin 3) (i : Fin (binaryExponents n).length),
      Φ m i ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup ((binaryExponents n).get i)) :=
    fun m i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [Φ, Function.update_self]; exact (ψT m).2.1
      · simp only [Φ, Function.update_of_ne hi]; exact hφ_irr i
  let f : Fin 3 → {θ ∈ TauCeti.irreducibleCharacters ℂ (binarySylowGroup n) |
      θ 1 = (2 ^ alphaNat n : ℂ)} :=
    fun m ↦ ⟨fun g ↦ ∏ i, Φ m i (g i),
      mem_irreducibleCharacters_binarySylowGroup_iff.mpr ⟨Φ m, hΦ_irr m, rfl⟩, by
        have hfac : ∀ i : Fin (binaryExponents n).length,
            Φ m i 1 = (2 ^ alphaTwoPow ((binaryExponents n).get i) : ℂ) := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp only [Φ, Function.update_self]; exact (ψT m).2.2
          · simp only [Φ, Function.update_of_ne hi]; exact_mod_cast hφ_deg i
        change ∏ i, Φ m i 1 = (2 ^ alphaNat n : ℂ)
        rw [Finset.prod_congr rfl fun i _ ↦ hfac i]
        norm_cast; rw [Finset.prod_pow_eq_pow_sum, alphaNat_def]⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ hψT_inj (Subtype.ext (by
    simpa [Φ] using eq_of_prod_depPi_irreducibleCharacters_eq (hΦ_irr a) (hΦ_irr b)
      (congrFun (congrArg Subtype.val hab)) i₀))
  simpa using Nat.card_le_card_of_injective f hf_inj

/-- **Proposition 5.3 (part 1)** (`prop: cd_n`, `main.tex:396–421`): for every $n \in \mathbb{N}$
and every Sylow $2$-subgroup $P$ of $\mathfrak{S}_n$,
$\mathrm{cd}(P) = \{2^j \mid 0 \le j \le \alpha_n\}$. -/
theorem characterDegrees_sylowTwo_eq (n : ℕ) (P : Sylow 2 (Equiv.Perm (Fin n))) :
    characterDegrees P = {d : ℕ | ∃ j ≤ alphaNat n, d = 2 ^ j} := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, e₁, -, -⟩ := exists_conj_mulEquiv_sylow P (binarySylow n)
  rw [characterDegrees_eq_of_mulEquiv (e₁.trans (binarySylowMulEquiv n).symm),
    characterDegrees_binarySylowGroup_eq]

/-- **Proposition 5.3 (part 2)** (`prop: cd_n`, `main.tex:396–421`): for every $n \ge 8$ and every
Sylow $2$-subgroup $P$ of $\mathfrak{S}_n$, $P$ admits at least $3$ distinct irreducible characters
of maximal degree $2^{\alpha_n}$. -/
theorem three_le_card_maxDegree_sylowTwo {n : ℕ} (hn : 8 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin n))) :
    3 ≤ Nat.card {θ ∈ TauCeti.irreducibleCharacters ℂ P | θ 1 = (2 ^ alphaNat n : ℂ)} := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, e₁, -, -⟩ := exists_conj_mulEquiv_sylow P (binarySylow n)
  rw [natCard_irreducibleCharacters_deg_eq_of_mulEquiv (e₁.trans (binarySylowMulEquiv n).symm)]
  exact three_le_card_maxDegree_binarySylowGroup hn

/-! ### Section 5: Hook-Diamond Inclusions for $\mathcal{H}_n^k$ (Lemmas 5.8 and 5.9) -/

/-- **Lemma 5.8** (`lem: O_diamond_2power`, $n + 1$ form): for every $n \in \mathbb{N}$ and
$i \ne j$, $\mathcal{H}_{2^n}^i \Diamond \mathcal{H}_{2^n}^j \subseteq
\mathcal{H}_{2^{n+1}}^{i+j+1}$. -/
theorem hookDiamond_hookDegreeSet_twoPow_succ_subset {n : ℕ}
    (P₁ : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) (P : Sylow 2 (Equiv.Perm (Fin (2 ^ (n + 1)))))
    {i j : ℕ} (hij : i ≠ j) :
    Equiv.cast (congrArg Nat.Partition (by rw [pow_succ, mul_two])) ''
      hookDiamond (hookDegreeSet P₁ i) (hookDegreeSet P₁ j) ⊆ hookDegreeSet P (i + j + 1) := by
  rw [hookDegreeSet_eq P₁ (sylowTwoPow n) i, hookDegreeSet_eq P₁ (sylowTwoPow n) j,
    hookDegreeSet_eq P (sylowTwoPow (n + 1)) (i + j + 1)]
  let _ : Fintype (sylowTwoPowSubgroup n) := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowSubgroup (n + 1)) := Fintype.ofFinite _
  rintro lam ⟨lam₀, hmem, rfl⟩
  rw [mem_hookDiamond_iff, mem_lrStar_iff] at hmem
  obtain ⟨⟨μ, hμ, ν, hν, hlr⟩, hlam₀⟩ := hmem
  have hpow : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, mul_two]
  obtain ⟨_, φ₁', hφ₁', hdeg₁'⟩ := mem_hookDegreeSet_sylowTwoPow_iff.mp hμ
  obtain ⟨_, φ₂', hφ₂', hdeg₂'⟩ := mem_hookDegreeSet_sylowTwoPow_iff.mp hν
  let φ₁ : sylowTwoPowGroup n → ℂ := φ₁' ∘ sylowTwoPowMulEquiv n
  let φ₂ : sylowTwoPowGroup n → ℂ := φ₂' ∘ sylowTwoPowMulEquiv n
  have hφ₁ := comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv n)
    (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hφ₁')
  have hφ₂ := comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv n)
    (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hφ₂')
  have hφ₁c : φ₁ ∘ (sylowTwoPowMulEquiv n).symm = φ₁' :=
    funext fun x ↦ congrArg φ₁' ((sylowTwoPowMulEquiv n).apply_symm_apply x)
  have hφ₂c : φ₂ ∘ (sylowTwoPowMulEquiv n).symm = φ₂' :=
    funext fun x ↦ congrArg φ₂' ((sylowTwoPowMulEquiv n).apply_symm_apply x)
  have hne : φ₁ ≠ φ₂ := fun h ↦ hij <| Nat.pow_right_injective (by decide : 2 ≤ 2) <|
    Nat.cast_injective (R := ℂ) (by
      have hc := congrFun h 1; push_cast; simpa [φ₁, φ₂, hdeg₁', hdeg₂'] using hc)
  have hconst : (wreathIndChar (G := sylowTwoPowGroup n) φ₁ φ₂ ∘
      (sylowTwoPowMulEquiv (n + 1)).symm) ∈ TauCeti.irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup (n + 1)).resFDRep
          (TauCeti.spechtModuleℂ (Equiv.cast (congrArg Nat.Partition hpow) lam₀))).character := by
    rw [wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_iff _ hφ₁ hφ₂ hne]
    exact ⟨μ, ν, by simpa [Equiv.cast_apply] using hlr.ne', hφ₁c.symm ▸ hφ₁', hφ₂c.symm ▸ hφ₂'⟩
  rw [mem_hookDegreeSet_sylowTwoPow_iff]
  refine ⟨(cast_mem_hookPartitions_iff hpow).mpr hlam₀, _, hconst, ?_⟩
  change wreathIndChar (G := sylowTwoPowGroup n) φ₁ φ₂
    ((sylowTwoPowMulEquiv (n + 1)).symm 1) = (2 ^ (i + j + 1) : ℂ)
  rw [map_one, wreathIndChar_sylowTwoPow_apply_one (n := n) rfl,
    show φ₁ 1 = (2 ^ i : ℂ) by simpa [φ₁] using hdeg₁',
    show φ₂ 1 = (2 ^ j : ℂ) by simpa [φ₂] using hdeg₂', pow_succ, pow_add]; ring

/-- **Lemma 5.8** (`lem: O_diamond_2power`, `main.tex:525–533`): for $1 \le n$ and $i \ne j$,
$\mathcal{H}_{2^{n-1}}^i \Diamond \mathcal{H}_{2^{n-1}}^j \subseteq \mathcal{H}_{2^n}^{i+j+1}$. -/
theorem hookDiamond_hookDegreeSet_twoPow_subset {n : ℕ} (hn : 1 ≤ n)
    (P₁ : Sylow 2 (Equiv.Perm (Fin (2 ^ (n - 1))))) (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n))))
    {i j : ℕ} (hij : i ≠ j) :
    Equiv.cast (congrArg Nat.Partition (by
        have : n = (n - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ, mul_two])) ''
      hookDiamond (hookDegreeSet P₁ i) (hookDegreeSet P₁ j) ⊆ hookDegreeSet P (i + j + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using hookDiamond_hookDegreeSet_twoPow_succ_subset P₁ P hij

private theorem multiHookDiamond_hookDegreeSet_subset_binary (n : ℕ)
    (P : Sylow 2 (Equiv.Perm (Fin n)))
    (Pi : ∀ i : Fin (binaryExponents n).length,
      Sylow 2 (Equiv.Perm (Fin (2 ^ (binaryExponents n).get i))))
    (j : Fin (binaryExponents n).length → ℕ) :
    multiHookDiamond (fun i ↦ 2 ^ (binaryExponents n).get i) (sum_two_pow_binaryExponents n)
        (fun i ↦ hookDegreeSet (Pi i) (j i)) ⊆ hookDegreeSet P (∑ i, j i) := by
  rw [hookDegreeSet_eq P (binarySylow n)]
  rw [show (fun i : Fin (binaryExponents n).length ↦ hookDegreeSet (Pi i) (j i)) =
      fun i ↦ hookDegreeSet (sylowTwoPow ((binaryExponents n).get i)) (j i) from
    funext fun i ↦ hookDegreeSet_eq (Pi i) (sylowTwoPow ((binaryExponents n).get i)) (j i)]
  let _ : Fintype (binarySylowSubgroup n) := Fintype.ofFinite _
  let _ : ∀ i : Fin (binaryExponents n).length,
      Fintype (sylowTwoPowSubgroup ((binaryExponents n).get i)) := fun _ ↦ Fintype.ofFinite _
  intro lam hmem
  rw [mem_multiHookDiamond_iff, mem_multiLRStar_iff] at hmem
  obtain ⟨⟨mu, hmu, hlr⟩, hlam_hook⟩ := hmem
  choose φ' hφ'_const hφ'_deg using fun i : Fin (binaryExponents n).length ↦
    (mem_hookDegreeSet_sylowTwoPow_iff.mp (hmu i)).2
  let φ : ∀ i : Fin (binaryExponents n).length,
      sylowTwoPowGroup ((binaryExponents n).get i) → ℂ :=
    fun i ↦ φ' i ∘ sylowTwoPowMulEquiv ((binaryExponents n).get i)
  have hφ_irr : ∀ i : Fin (binaryExponents n).length,
      φ i ∈ TauCeti.irreducibleCharacters ℂ (sylowTwoPowGroup ((binaryExponents n).get i)) :=
    fun i ↦ comp_mem_irreducibleCharacters_of_mulEquiv
      (sylowTwoPowMulEquiv ((binaryExponents n).get i))
      (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ (hφ'_const i))
  have hφ_comp : ∀ i : Fin (binaryExponents n).length,
      φ i ∘ (sylowTwoPowMulEquiv ((binaryExponents n).get i)).symm = φ' i :=
    fun i ↦ funext fun x ↦ congrArg (φ' i) ((sylowTwoPowMulEquiv _).apply_symm_apply x)
  have hconst := (prodChar_mem_irreducibleConstituents_binarySylow_iff lam hφ_irr).mpr
    ⟨mu, hlr.ne', fun i ↦ (hφ_comp i).symm ▸ hφ'_const i⟩
  rw [mem_hookDegreeSet_binarySylow_iff]
  refine ⟨hlam_hook, _, hconst, ?_⟩
  change ∏ i : Fin (binaryExponents n).length, φ i (((binarySylowMulEquiv n).symm 1) i) =
    (2 ^ ∑ i, j i : ℂ)
  rw [map_one]
  have hd : ∀ i : Fin (binaryExponents n).length, φ i 1 = (2 ^ j i : ℂ) := fun i ↦ by
    simpa [φ] using hφ'_deg i
  have h1 : ∀ i : Fin (binaryExponents n).length,
      (1 : binarySylowGroup n) i = (1 : sylowTwoPowGroup ((binaryExponents n).get i)) :=
    fun _ ↦ rfl
  simp_rw [h1]; rw [Finset.prod_congr rfl fun i _ ↦ hd i]
  norm_cast; rw [Finset.prod_pow_eq_pow_sum]

private theorem multiHookDiamond_hookDegreeSet_congr {n r : ℕ} {e₁ e₂ : Fin r → ℕ}
    (heq : e₁ = e₂) (h₁ : ∑ i, 2 ^ e₁ i = n) (h₂ : ∑ i, 2 ^ e₂ i = n)
    (P : Sylow 2 (Equiv.Perm (Fin n)))
    (Pi : ∀ i : Fin r, Sylow 2 (Equiv.Perm (Fin (2 ^ e₁ i)))) (j : Fin r → ℕ)
    (hsub : ∀ Pi' : ∀ i : Fin r, Sylow 2 (Equiv.Perm (Fin (2 ^ e₂ i))),
      multiHookDiamond (fun i ↦ 2 ^ e₂ i) h₂ (fun i ↦ hookDegreeSet (Pi' i) (j i)) ⊆
        hookDegreeSet P (∑ i, j i)) :
    multiHookDiamond (fun i ↦ 2 ^ e₁ i) h₁ (fun i ↦ hookDegreeSet (Pi i) (j i)) ⊆
      hookDegreeSet P (∑ i, j i) := by
  subst heq; exact hsub Pi

/-- **Lemma 5.9** (`lem: O_diamond_general`, `main.tex:535–541`): for the binary expansion
$n = \sum_{i=1}^r 2^{e_i}$ ($e$ strictly decreasing) and any exponents $j_i \in \mathbb{N}$,
$\mathcal{H}_{2^{e_1}}^{j_1} \Diamond \cdots \Diamond \mathcal{H}_{2^{e_r}}^{j_r} \subseteq
\mathcal{H}_n^{\sum_i j_i}$. -/
theorem multiHookDiamond_hookDegreeSet_subset {n r : ℕ}
    (e : Fin r → ℕ) (he : StrictAnti e) (hsum : ∑ i, 2 ^ e i = n)
    (P : Sylow 2 (Equiv.Perm (Fin n)))
    (Pi : ∀ i : Fin r, Sylow 2 (Equiv.Perm (Fin (2 ^ e i)))) (j : Fin r → ℕ) :
    multiHookDiamond (fun i ↦ 2 ^ e i) hsum (fun i ↦ hookDegreeSet (Pi i) (j i)) ⊆
      hookDegreeSet P (∑ i, j i) := by
  have hlist : List.ofFn e = binaryExponents n := binaryExponents_eq_iff.mpr ⟨he, hsum⟩
  have hr : r = (binaryExponents n).length := by
    simpa [List.length_ofFn] using congrArg List.length hlist
  subst hr
  refine multiHookDiamond_hookDegreeSet_congr (e₂ := fun i ↦ (binaryExponents n).get i)
    (funext fun i ↦ by
      have hi : (List.ofFn e)[i.1] = (binaryExponents n)[i.1] := by simp [hlist]
      simpa using hi)
    hsum (sum_two_pow_binaryExponents n) P Pi j fun Pi' ↦
      multiHookDiamond_hookDegreeSet_subset_binary n P Pi' j

/-! ### Section 6: The Threshold Sequence $\tau_n$ (Definition 5.12) -/

/-- The threshold sequence $\tau_n$ for maximal-degree hook characters of $\mathfrak{S}_{2^n}$,
extended by $\tau_0 = 1$ for odd-integer binary expansions. -/
def tauBound : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 7 | 4 => 13 | 5 => 26
  | n + 6 => 2 ^ (n + 5) + 2 ^ (n + 4) + 2 ^ (n + 1) + 2 ^ n

/-- Value `tauBound 0 = 1`. -/ @[simp] theorem tauBound_zero : tauBound 0 = 1 := rfl
/-- Value `tauBound 1 = 2`. -/ @[simp] theorem tauBound_one : tauBound 1 = 2 := rfl
/-- Value `tauBound 2 = 3`. -/ @[simp] theorem tauBound_two : tauBound 2 = 3 := rfl
/-- Value `tauBound 3 = 7`. -/ @[simp] theorem tauBound_three : tauBound 3 = 7 := rfl
/-- Value `tauBound 4 = 13`. -/ @[simp] theorem tauBound_four : tauBound 4 = 13 := rfl
/-- Value `tauBound 5 = 26`. -/ @[simp] theorem tauBound_five : tauBound 5 = 26 := rfl
/-- Value `tauBound 6 = 51`. -/ @[simp] theorem tauBound_six : tauBound 6 = 51 := rfl

private theorem tauBound_add_six (k : ℕ) : tauBound (k + 6) = 51 * 2 ^ k := by
  change 2 ^ (k + 5) + 2 ^ (k + 4) + 2 ^ (k + 1) + 2 ^ k = 51 * 2 ^ k; ring

/-- Closed form $\tau_n = 2^{n-1} + 2^{n-2} + 2^{n-5} + 2^{n-6}$ for $n \ge 6$. -/
theorem tauBound_eq_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    tauBound n = 2 ^ (n - 1) + 2 ^ (n - 2) + 2 ^ (n - 5) + 2 ^ (n - 6) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [tauBound]

/-- Doubling recurrence $\tau_{n + 1} = 2 \tau_n$ for $n \ge 6$. -/
theorem tauBound_succ_of_six_le {n : ℕ} (hn : 6 ≤ n) : tauBound (n + 1) = 2 * tauBound n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 6 + 1 = (k + 1) + 6 by omega, tauBound_add_six, tauBound_add_six, pow_succ]; ring

/-- Strict lower-half bound $2^n < 2 \tau_n$ for every $n \in \mathbb{N}$. -/
theorem pow_lt_two_mul_tauBound : ∀ n : ℕ, 2 ^ n < 2 * tauBound n
  | 0 | 1 | 2 | 3 | 4 | 5 => by decide
  | k + 6 => by
      rw [tauBound_add_six, show 2 ^ (k + 6) = 64 * 2 ^ k by ring]
      have := Nat.two_pow_pos k; omega

/-- Upper bound $\tau_n \le 2^n$ for every $n \in \mathbb{N}$. -/
theorem tauBound_le_pow : ∀ n : ℕ, tauBound n ≤ 2 ^ n
  | 0 | 1 | 2 | 3 | 4 | 5 => by decide
  | k + 6 => by rw [tauBound_add_six, show 2 ^ (k + 6) = 64 * 2 ^ k by ring]; omega

/-- Active-box range $2^{n - 1} + 1 \le \tau_n \le 2^n$ for $n \ge 1$. -/
theorem tauBound_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) + 1 ≤ tauBound n ∧ tauBound n ≤ 2 ^ n := by
  refine ⟨?_, tauBound_le_pow n⟩
  have hlt := pow_lt_two_mul_tauBound n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]; rw [pow_succ] at hlt; omega

/-- Majority inequality $2^n \le 2 (2 \tau_n - 2^n)$ for every $n \in \mathbb{N}$. -/
theorem two_mul_tauBound_sub_pow_ge : ∀ n : ℕ, 2 ^ n ≤ 2 * (2 * tauBound n - 2 ^ n)
  | 0 | 1 | 2 | 3 | 4 | 5 => by decide
  | k + 6 => by rw [tauBound_add_six, show 2 ^ (k + 6) = 64 * 2 ^ k by ring]; omega

/-- Strict majority inequality $2^n < 2 (2 \tau_n - 2^n)$ for every $n \ne 2$. -/
theorem two_mul_tauBound_sub_pow_gt : ∀ {n : ℕ}, n ≠ 2 → 2 ^ n < 2 * (2 * tauBound n - 2 ^ n)
  | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ => by decide
  | 2, h => absurd rfl h
  | k + 6, _ => by
      rw [tauBound_add_six, show 2 ^ (k + 6) = 64 * 2 ^ k by ring]
      have := Nat.two_pow_pos k; omega

end Papers.arxiv_2301_07580
