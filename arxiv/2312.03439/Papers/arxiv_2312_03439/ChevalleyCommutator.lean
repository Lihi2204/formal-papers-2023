module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03439.IteratedCommutators
public import Papers.arxiv_2312_03439.StructureConstants
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Basic

/-!
# Chevalley Commutator Identities and Root-Subgroup Separation

This module formalizes §1.3 of Kolesnikov–Polovinkina (`arXiv:2312.03439v1`): torus-based
root-subgroup separation `signedRootSubgroup_ne_of_ne` over characteristic-zero fields, the
sign-adjusted $F_4$ root elements `f4SignedRootSubgroup`, Carter's rational coefficients
$M_{r,s,i}$ and $C_{ij,rs}$, the general one-factor and two-factor Chevalley commutator identities
for $[x_s(u), x_r(t)]$ and $[x_{-s}(u), x_{-r}(t)]$ over arbitrary commutative rings, and the
general line 2284 printed-formula disproof, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_03439.signedRootSubgroup_ne_of_ne`: distinct roots yield distinct nontrivial
  root-subgroup elements over any characteristic-zero field.
* `Papers.arxiv_2312_03439.f4SignedRootSubgroup`: sign-adjusted Chevalley root element
  $x_\alpha(u) \in F_4.\mathrm{chevalleyGroup}\;R$ associated with `s : ExtraspecialSigns`.
* `Papers.arxiv_2312_03439.chevalleyM`, `chevalleyC`: Carter's commutator coefficients
  $M_{r,s,i}$ and $C_{ij,rs}$ together with their positive/negative-root symmetries.
* `Papers.arxiv_2312_03439.signedRootSubgroup_comm_case1`,
  `signedRootSubgroup_comm_neg_case1`, `signedRootSubgroup_comm_case2`,
  `signedRootSubgroup_comm_neg_case2`, `signedRootSubgroup_comm_case3`,
  `signedRootSubgroup_comm_neg_case3`, `f4SignedRootSubgroup_comm_case1`,
  `f4SignedRootSubgroup_comm_case2`, `f4SignedRootSubgroup_comm_case3`: exact Chevalley commutator
  identities for cases 1)–3) of §1.3 over arbitrary commutative rings.
* `Papers.arxiv_2312_03439.signedRootSubgroup_comm_neg_case1_printedLine2284_ne`: general
  disproof of the line 2284 typo printing $x_{r+s}(-N_{sr} t u)$ in place of $x_{-r-s}(-N_{sr} t u)$
  over any characteristic-zero field.

## Source correspondence

* §1.3 (lines 2224–2315 of `arXiv:2312.03439v1`): Carter's commutator coefficients $M_{r,s,i}$,
  $C_{ij,rs}$ and cases 1)–3) for $[x_s(u), x_r(t)]$ and $[x_{-s}(u), x_{-r}(t)]$.

## Formalization Notes

* In §1.3, line 2284 of `arXiv:2312.03439v1`, the formula prints
  $[x_{-s}(u), x_{-r}(t)] = x_{-r-s}(C_{11,-r,-s}(-t) u) = x_{r+s}(-N_{sr} t u)$ with $x_{r+s}$
  on the right-hand side instead of $x_{-r-s}$. We prove the repaired identity
  `signedRootSubgroup_comm_neg_case1` and refute the literal printed formula over any
  characteristic-zero field in `signedRootSubgroup_comm_neg_case1_printedLine2284_ne`.
* In §1.3 Cases 2)–3) (lines 2226, 2287–2315 of `arXiv:2312.03439v1`), the source states the
  2-factor commutator formulas for an arbitrary reduced indecomposable root system $\Phi$ over a
  field $K$ assuming only $2r+s \in \Phi, r+2s \notin \Phi$ (Case 2) or
  $2r+s \notin \Phi, r+2s \in \Phi$ (Case 3). Because length-4 root strings in type $G_2$ produce
  additional higher factors, `signedRootSubgroup_comm_case2`, `signedRootSubgroup_comm_neg_case2`,
  `signedRootSubgroup_comm_case3`, `signedRootSubgroup_comm_neg_case3`, and their `F4`
  specializations explicitly include $3r+s, 3r+2s \notin \Phi$ (Case 2) and $r+3s \notin \Phi$
  (Case 3)—all automatic for $F_4$ and every non-$G_2$ type—while generalizing $K$ to any
  `[CommRing R]`.
-/

public section

namespace Papers.arxiv_2312_03439

open Multiplicative
open TauCeti TauCeti.DynkinType
open scoped commutatorElement

local notation "scDatum" => DynkinType.simplyConnectedRootDatum
local notation "scChev" => DynkinType.scChevalleyDatum

/-! ### 1. Root-Subgroup Separation over Fields and Type-$F_4$ Root Elements -/

private theorem signedRootSubgroup_nsmul {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (α : Fin t.numRoots) {R : Type*} [CommRing R]
    (u : R) (n : ℕ) :
    (signedRootSubgroup η α u) ^ n = signedRootSubgroup η α ((n : R) * u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← signedRootSubgroup_add, Nat.cast_succ, add_mul, one_mul]

private theorem signedRootSubgroup_reflectionPerm_self_ne {t : DynkinType} {ht : t.Valid}
    (α : Fin t.numRoots) : (scDatum t ht).reflectionPerm α α ≠ α := by
  intro h
  have h1 := (scDatum t ht).root_reflectionPerm α α
  rw [h, RootPairing.reflection_apply_self] at h1
  have hz : (scDatum t ht).root α = 0 := by
    ext k; have hk := congr_fun h1 k; simp only [Pi.neg_apply, Pi.zero_apply] at hk ⊢; omega
  exact (scDatum t ht).ne_zero α hz

/-- Distinct roots produce distinct nontrivial root-subgroup elements over any characteristic-zero
field `K`, separated via the torus pinning equation `torusPoints_conj_rootSubgroupPoints`. -/
theorem signedRootSubgroup_ne_of_ne {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {α β : Fin t.numRoots} (hne : α ≠ β)
    {K : Type*} [Field K] [CharZero K] {u v : K} (hu : u ≠ 0) :
    signedRootSubgroup η α u ≠ signedRootSubgroup η β v := by
  by_cases hv : v = 0
  · subst hv; simp [signedRootSubgroup_eq_one_iff, hu]
  intro heq
  let D := scChev t ht
  have hroot_ne : (scDatum t ht).root α ≠ (scDatum t ht).root β :=
    (scDatum t ht).root.injective.ne hne
  have hcoord_ne : D.coordinateRoot α ≠ D.coordinateRoot β := by
    intro hc; apply hroot_ne
    rw [← D.sum_coordinateRoot_smul α, ← D.sum_coordinateRoot_smul β, hc]
  obtain ⟨i, hab⟩ := not_forall.mp (mt funext hcoord_ne)
  let a : ℤ := D.coordinateRoot α i
  let b : ℤ := D.coordinateRoot β i
  let twoU : Kˣ := Units.mk0 (2 : K) two_ne_zero
  let s : Fin t.rank → Kˣ := fun j ↦ if j = i then twoU else 1
  have hchar (γ : Fin t.numRoots) :
      torusCharacter s (D.coordinateRoot γ) = twoU ^ (D.coordinateRoot γ i) := by
    rw [torusCharacter_def, Fintype.prod_eq_single i (fun j hji ↦ by simp [s, hji])]
    simp [s]
  have hconj := congr_arg (fun g ↦ D.torusPoints K s * g * (D.torusPoints K s)⁻¹) heq
  have hstep (γ : Fin t.numRoots) (w : K) :
      D.torusPoints K s * signedRootSubgroup η γ w * (D.torusPoints K s)⁻¹ =
        signedRootSubgroup η γ ((2 : K) ^ (D.coordinateRoot γ i) * w) := by
    rw [signedRootSubgroup_def, D.torusPoints_conj_rootSubgroupPoints, hchar γ]
    have hval : ((twoU ^ D.coordinateRoot γ i : Kˣ) : K) = (2 : K) ^ (D.coordinateRoot γ i) := by
      rw [Units.val_zpow_eq_zpow_val]; rfl
    rw [hval, mul_left_comm, ← signedRootSubgroup_def]
  rw [hstep α u, hstep β v] at hconj
  let m : ℕ := max a.natAbs b.natAbs
  have ha_nonneg : 0 ≤ a + (m : ℤ) := by dsimp only [m, a]; omega
  have hb_nonneg : 0 ≤ b + (m : ℤ) := by dsimp only [m, b]; omega
  let pa : ℕ := (a + (m : ℤ)).toNat
  let pb : ℕ := (b + (m : ℤ)).toNat
  have hpow1 := congr_arg (· ^ (2 ^ m)) hconj
  have hpow2 := congr_arg (· ^ (2 ^ pa)) heq
  rw [signedRootSubgroup_nsmul, signedRootSubgroup_nsmul] at hpow1 hpow2
  have hscale (c : ℤ) (hc : 0 ≤ c + (m : ℤ)) (w : K) :
      ((2 ^ m : ℕ) : K) * ((2 : K) ^ c * w) =
        ((2 ^ (c + (m : ℤ)).toNat : ℕ) : K) * w := by
    have h2m : ((2 ^ m : ℕ) : K) = (2 : K) ^ (m : ℤ) := by
      rw [zpow_natCast]; push_cast; rfl
    have h2p : ((2 ^ (c + (m : ℤ)).toNat : ℕ) : K) = (2 : K) ^ (c + (m : ℤ)) := by
      have hcast : ((c + (m : ℤ)).toNat : ℤ) = c + (m : ℤ) := Int.toNat_of_nonneg hc
      conv_rhs => rw [← hcast, zpow_natCast]
      push_cast; rfl
    rw [h2m, h2p, ← mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : K) ≠ 0), add_comm (m : ℤ) c]
  rw [hscale a ha_nonneg u, hscale b hb_nonneg v] at hpow1
  have hsame : signedRootSubgroup η β (((2 ^ pa : ℕ) : K) * v) =
      signedRootSubgroup η β (((2 ^ pb : ℕ) : K) * v) := hpow2.symm.trans hpow1
  have hcoeff := mul_right_cancel₀ hv (signedRootSubgroup_injective η β K hsame)
  have hnat : pa = pb := Nat.pow_right_injective (by norm_num : 1 < 2) (Nat.cast_injective hcoeff)
  have hint : a + (m : ℤ) = b + (m : ℤ) := by
    have ha' : ((pa : ℕ) : ℤ) = a + (m : ℤ) := Int.toNat_of_nonneg ha_nonneg
    have hb' : ((pb : ℕ) : ℤ) = b + (m : ℤ) := Int.toNat_of_nonneg hb_nonneg
    linarith [congr_arg Int.ofNat hnat]
  exact hab (add_right_cancel hint)

/-- Sign-adjusted Chevalley root element $x_\alpha(u)$ in `F4.chevalleyGroup valid_F4 R` for a
root index `α : Fin 48` of `f4SimplyConnectedRootDatum` and extraspecial signs
`s : ExtraspecialSigns`. -/
noncomputable def f4SignedRootSubgroup (s : ExtraspecialSigns) (α : Fin 48)
    {R : Type*} [CommRing R] (u : R) : F4.chevalleyGroup valid_F4 R :=
  signedRootSubgroup (f4SignChoice s) (f4RootIndex α) u

/-- Unfolding identity for `f4SignedRootSubgroup`. -/
theorem f4SignedRootSubgroup_def (s : ExtraspecialSigns) (α : Fin 48)
    {R : Type*} [CommRing R] (u : R) :
    f4SignedRootSubgroup s α u = signedRootSubgroup (f4SignChoice s) (f4RootIndex α) u := by
  rfl

/-- `f4SignedRootSubgroup s α` maps `0` to `1`. -/
@[simp] theorem f4SignedRootSubgroup_zero (s : ExtraspecialSigns) (α : Fin 48)
    {R : Type*} [CommRing R] : f4SignedRootSubgroup s α (0 : R) = 1 :=
  signedRootSubgroup_zero _ _

/-- `f4SignedRootSubgroup s α` turns addition into group multiplication. -/
@[simp] theorem f4SignedRootSubgroup_add (s : ExtraspecialSigns) (α : Fin 48)
    {R : Type*} [CommRing R] (u v : R) :
    f4SignedRootSubgroup s α (u + v) =
      f4SignedRootSubgroup s α u * f4SignedRootSubgroup s α v :=
  signedRootSubgroup_add _ _ u v

/-- `f4SignedRootSubgroup s α` turns negation into inversion. -/
@[simp] theorem f4SignedRootSubgroup_neg (s : ExtraspecialSigns) (α : Fin 48)
    {R : Type*} [CommRing R] (u : R) :
    f4SignedRootSubgroup s α (-u) = (f4SignedRootSubgroup s α u)⁻¹ :=
  signedRootSubgroup_neg _ _ u

/-- `f4SignedRootSubgroup s α` is injective for every commutative ring `R`. -/
theorem f4SignedRootSubgroup_injective (s : ExtraspecialSigns) (α : Fin 48)
    (R : Type*) [CommRing R] : Function.Injective (f4SignedRootSubgroup s α (R := R)) :=
  signedRootSubgroup_injective (f4SignChoice s) (f4RootIndex α) R

/-- `f4SignedRootSubgroup s α u = 1` if and only if `u = 0`. -/
@[simp] theorem f4SignedRootSubgroup_eq_one_iff (s : ExtraspecialSigns) (α : Fin 48)
    {R : Type*} [CommRing R] {u : R} : f4SignedRootSubgroup s α u = 1 ↔ u = 0 :=
  signedRootSubgroup_eq_one_iff _ _

/-- Distinct $F_4$ roots yield distinct nontrivial root-subgroup elements over any
characteristic-zero field `K`. -/
theorem f4SignedRootSubgroup_ne_of_ne (s : ExtraspecialSigns) {α β : Fin 48} (hne : α ≠ β)
    {K : Type*} [Field K] [CharZero K] {u v : K} (hu : u ≠ 0) :
    f4SignedRootSubgroup s α u ≠ f4SignedRootSubgroup s β v :=
  signedRootSubgroup_ne_of_ne (f4SignChoice s) ((Fin.cast_injective _).ne hne) hu

/-- Reversing the commutator order inverts the commutator:
$[x_r(t), x_s(u)] = [x_s(u), x_r(t)]⁻¹$. -/
theorem f4_commutator_swap (s : ExtraspecialSigns) (rRoot sRoot : Fin 48)
    {R : Type*} [CommRing R] (t u : R) :
    iteratedCommutator (f4SignedRootSubgroup s rRoot t) (f4SignedRootSubgroup s sRoot u) 1 =
      (iteratedCommutator (f4SignedRootSubgroup s sRoot u)
        (f4SignedRootSubgroup s rRoot t) 1)⁻¹ := by
  simp only [iteratedCommutator_one]; group

/-! ### 2. §1.3 Carter Coefficients and General Commutator Formulas -/

private noncomputable def rootStepAdd? (t : DynkinType) (ht : t.Valid)
    (r s : Fin t.numRoots) : ℕ → Option (Fin t.numRoots)
  | 0 => some s
  | k + 1 => (rootStepAdd? t ht r s k).bind (rootAdd? t ht r)

/-- Carter's rational coefficient $M_{r,s,i} = \frac{1}{i!} N_{r,s} N_{r,r+s} \cdots
N_{r,(i-1)r+s}$ (`arXiv:2312.03439v1`, §1.3 line 2248). -/
noncomputable def chevalleyM {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (r s : Fin t.numRoots) : ℕ → ℚ
  | 0 => 1
  | i + 1 =>
    match rootStepAdd? t ht r s i with
    | some curr => chevalleyM η r s i * (signedStructureConstant η r curr : ℚ) / (i + 1 : ℚ)
    | none => 0

/-- Carter's commutator coefficients $C_{ij,rs}$ for pairs $(i,j)$ appearing in Chevalley's
commutator formula (`arXiv:2312.03439v1`, §1.3 lines 2239–2244). -/
noncomputable def chevalleyC {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (i j : ℕ) (r s : Fin t.numRoots) : ℚ :=
  if j = 1 then chevalleyM η r s i
  else if i = 1 then (-1 : ℚ) ^ j * chevalleyM η s r j
  else if i = 3 ∧ j = 2 then
    match rootAdd? t ht r s with
    | some γ => (1 / 3 : ℚ) * chevalleyM η γ r 2
    | none => 0
  else if i = 2 ∧ j = 3 then
    match rootAdd? t ht r s with
    | some γ => (-2 / 3 : ℚ) * chevalleyM η γ s 2
    | none => 0
  else 0

/-- Evaluation of $M_{r,s,1} = N_{r,s}$. -/
@[simp] theorem chevalleyM_one {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (r s : Fin t.numRoots) :
    chevalleyM η r s 1 = (signedStructureConstant η r s : ℚ) := by
  simp [chevalleyM, rootStepAdd?]

/-- Evaluation of $M_{r,s,2} = \frac{1}{2} N_{r,s} N_{r,r+s}$ when `root γ = root r + root s`. -/
theorem chevalleyM_two {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {r s γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s) :
    chevalleyM η r s 2 =
      (1 / 2 : ℚ) * (signedStructureConstant η r s : ℚ) * (signedStructureConstant η r γ : ℚ) := by
  simp only [chevalleyM, rootStepAdd?, Option.bind_some, rootAdd?_eq_some_iff.mpr hγ]; ring

/-- §1.3 lines 2254–2259: $C_{11,r,s} = N_{r,s} = -N_{s,r}$ and $C_{11,-r,-s} = N_{s,r}$. -/
theorem chevalleyC_one_one {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) (r s : Fin t.numRoots) :
    chevalleyC η 1 1 r s = (signedStructureConstant η r s : ℚ) ∧
      chevalleyC η 1 1 r s = -(signedStructureConstant η s r : ℚ) ∧
      chevalleyC η 1 1 ((scDatum t ht).reflectionPerm r r)
        ((scDatum t ht).reflectionPerm s s) = (signedStructureConstant η s r : ℚ) := by
  refine ⟨by simp [chevalleyC], ?_, ?_⟩
  · simp [chevalleyC, signedStructureConstant_skew η s r]
  · simp [chevalleyC, signedStructureConstant_reflectionPerm_self,
      signedStructureConstant_skew η s r]

private theorem root_neg_add_eq {t : DynkinType} {ht : t.Valid}
    {r s γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s) :
    (scDatum t ht).root ((scDatum t ht).reflectionPerm γ γ) =
      (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
        (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) := by
  simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  rw [hγ]; abel

private theorem root_neg_nsmul_add_eq {t : DynkinType} {ht : t.Valid}
    {r s δ : Fin t.numRoots} {a b : ℕ}
    (hδ : (scDatum t ht).root δ = a • (scDatum t ht).root r + b • (scDatum t ht).root s) :
    (scDatum t ht).root ((scDatum t ht).reflectionPerm δ δ) =
      a • (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
        b • (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) := by
  simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  rw [hδ]; module

private theorem root_neg_nsmul_add_notMem {t : DynkinType} {ht : t.Valid}
    {r s : Fin t.numRoots} {a b : ℕ}
    (h : a • (scDatum t ht).root r + b • (scDatum t ht).root s ∉
      Set.range (scDatum t ht).root) :
    a • (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
        b • (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) ∉
      Set.range (scDatum t ht).root := by
  rintro ⟨q, hq⟩
  refine h ⟨(scDatum t ht).reflectionPerm q q, ?_⟩
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hq]
  simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  module

/-- §1.3 lines 2262–2266: $C_{21,r,s} = C_{21,-r,-s} = -\frac{1}{2} N_{s,r} N_{r,r+s}$ when
`root γ = root r + root s`. -/
theorem chevalleyC_two_one {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {r s γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s) :
    chevalleyC η 2 1 r s =
        -(1 / 2 : ℚ) * (signedStructureConstant η s r : ℚ) *
          (signedStructureConstant η r γ : ℚ) ∧
      chevalleyC η 2 1 ((scDatum t ht).reflectionPerm r r)
          ((scDatum t ht).reflectionPerm s s) =
        -(1 / 2 : ℚ) * (signedStructureConstant η s r : ℚ) *
          (signedStructureConstant η r γ : ℚ) := by
  simp only [chevalleyC, ite_true, chevalleyM_two η hγ,
    chevalleyM_two η (root_neg_add_eq hγ), signedStructureConstant_skew η s r,
    signedStructureConstant_reflectionPerm_self]
  push_cast; exact ⟨by ring, by ring⟩

/-- §1.3 lines 2270–2274: $C_{12,r,s} = C_{12,-r,-s} = \frac{1}{2} N_{s,r} N_{s,r+s}$ when
`root γ = root r + root s`. -/
theorem chevalleyC_one_two {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {r s γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s) :
    chevalleyC η 1 2 r s =
        (1 / 2 : ℚ) * (signedStructureConstant η s r : ℚ) *
          (signedStructureConstant η s γ : ℚ) ∧
      chevalleyC η 1 2 ((scDatum t ht).reflectionPerm r r)
          ((scDatum t ht).reflectionPerm s s) =
        (1 / 2 : ℚ) * (signedStructureConstant η s r : ℚ) *
          (signedStructureConstant η s γ : ℚ) := by
  have hγ_comm : (scDatum t ht).root γ = (scDatum t ht).root s + (scDatum t ht).root r :=
    hγ.trans (add_comm _ _)
  simp only [chevalleyC, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, chevalleyM_two η hγ_comm,
    chevalleyM_two η (root_neg_add_eq hγ_comm), signedStructureConstant_reflectionPerm_self]
  push_cast; exact ⟨by ring, by ring⟩

/-- Exact divisibility `2 ∣ N_{α,β} * N_{α,α+β}` for signed structure constants whenever
`root γ = root α + root β`. -/
theorem two_dvd_signedStructureConstant_mul {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {α β γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β) :
    2 ∣ signedStructureConstant η α β * signedStructureConstant η α γ := by
  have hdvd := two_dvd_structureConstant_mul_structureConstant (t := t) (ht := ht) hγ
  by_cases hδ : (scDatum t ht).root α + (scDatum t ht).root γ ∈ Set.range (scDatum t ht).root
  · obtain ⟨δ, hδ⟩ := hδ
    rw [signedStructureConstant_of_root_eq_add η hγ, signedStructureConstant_of_root_eq_add η hδ]
    have hmul :
        ((η.sign α : ℤ) * (η.sign β : ℤ) * (η.sign γ : ℤ) * t.structureConstant ht α β) *
          ((η.sign α : ℤ) * (η.sign γ : ℤ) * (η.sign δ : ℤ) * t.structureConstant ht α γ) =
        ((η.sign α : ℤ) * (η.sign β : ℤ) * (η.sign γ : ℤ) *
          ((η.sign α : ℤ) * (η.sign γ : ℤ) * (η.sign δ : ℤ))) *
          (t.structureConstant ht α β * t.structureConstant ht α γ) := by ring
    rw [hmul]; exact dvd_mul_of_dvd_right hdvd _
  · rw [signedStructureConstant_eq_zero η hδ, mul_zero]; exact dvd_zero 2

private theorem int_neg_mul_ediv_two {a u : ℤ} (ha : 2 ∣ a) :
    -(a * u) / 2 = -(a / 2) * u := by
  rcases ha with ⟨q, rfl⟩
  have h1 : -(2 * q * u) = 2 * (-q * u) := by ring
  have h2 : 2 * q / 2 = q := Int.mul_ediv_cancel_left q (by decide)
  rw [h1, h2, Int.mul_ediv_cancel_left (-q * u) (by decide)]

private theorem iteratedCommutator_one_signedRootSubgroup_eq_commutatorElement
    {t : DynkinType} {ht : t.Valid} (η : ChevalleySignChoice t ht)
    (α β : Fin t.numRoots) {R : Type*} [CommRing R] (u v : R) :
    iteratedCommutator (signedRootSubgroup η α u) (signedRootSubgroup η β v) 1 =
      ⁅(scChev t ht).rootSubgroupPoints α R (ofAdd (-((η.sign α : ℤ) : R) * u)),
       (scChev t ht).rootSubgroupPoints β R (ofAdd (-((η.sign β : ℤ) : R) * v))⁆ := by
  have hi (γ : Fin t.numRoots) (w : R) :
      (signedRootSubgroup η γ w)⁻¹ =
        (scChev t ht).rootSubgroupPoints γ R (ofAdd (-((η.sign γ : ℤ) : R) * w)) := by
    rw [← signedRootSubgroup_neg, signedRootSubgroup_def]
    congr 2; ring
  have hpos (γ : Fin t.numRoots) (w : R) :
      signedRootSubgroup η γ w =
        ((scChev t ht).rootSubgroupPoints γ R (ofAdd (-((η.sign γ : ℤ) : R) * w)))⁻¹ := by
    rw [← hi, inv_inv]
  rw [iteratedCommutator_one, commutatorElement_def]
  conv_lhs => rw [hi α u, hi β v, hpos α u, hpos β v]

private theorem units_val_sq (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private theorem units_int_cast_sq {R : Type*} [Ring R] (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- §1.3 Case 1 (positive): if $r+s \in \Phi$ and $2r+s, r+2s \notin \Phi$, then
$[x_s(u), x_r(t)] = x_{r+s}(N_{sr} t u)$ over every commutative ring `R`. -/
theorem signedRootSubgroup_comm_case1 {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {r s γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s)
    (h2r : 2 • (scDatum t ht).root r + (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    (h2s : (scDatum t ht).root r + 2 • (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    {R : Type*} [CommRing R] (u tParam : R) :
    iteratedCommutator (signedRootSubgroup η s u) (signedRootSubgroup η r tParam) 1 =
      signedRootSubgroup η γ ((signedStructureConstant η s r : R) * (tParam * u)) := by
  rw [iteratedCommutator_one_signedRootSubgroup_eq_commutatorElement,
    (scChev t ht).commutatorElement_rootSubgroup_of_root_eq_add
      (hγ.trans (add_comm _ _)) (by simpa [add_comm] using h2s) (by simpa [add_comm] using h2r),
    rootSubgroupPoints_eq_signedRootSubgroup η γ,
    signedStructureConstant_of_root_eq_add η (hγ.trans (add_comm _ _))]
  congr 1; push_cast; ring

/-- §1.3 Case 1 (negative, repaired): if $r+s \in \Phi$ and $2r+s, r+2s \notin \Phi$, then
$[x_{-s}(u), x_{-r}(t)] = x_{-r-s}(-N_{sr} t u)$ over every commutative ring `R`. -/
theorem signedRootSubgroup_comm_neg_case1 {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {r s γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s)
    (h2r : 2 • (scDatum t ht).root r + (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    (h2s : (scDatum t ht).root r + 2 • (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    {R : Type*} [CommRing R] (u tParam : R) :
    iteratedCommutator
        (signedRootSubgroup η ((scDatum t ht).reflectionPerm s s) u)
        (signedRootSubgroup η ((scDatum t ht).reflectionPerm r r) tParam) 1 =
      signedRootSubgroup η ((scDatum t ht).reflectionPerm γ γ)
        (((-signedStructureConstant η s r : ℤ) : R) * (tParam * u)) := by
  have h2r' : 2 • (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
      (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) ∉
      Set.range (scDatum t ht).root := by
    simpa only [one_nsmul] using
      root_neg_nsmul_add_notMem (a := 2) (b := 1) (by simpa only [one_nsmul] using h2r)
  have h2s' : (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
      2 • (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) ∉
      Set.range (scDatum t ht).root := by
    simpa only [one_nsmul] using
      root_neg_nsmul_add_notMem (a := 1) (b := 2) (by simpa only [one_nsmul] using h2s)
  rw [signedRootSubgroup_comm_case1 η (root_neg_add_eq hγ) h2r' h2s',
    signedStructureConstant_reflectionPerm_self]

/-- Erratum disproof for §1.3 line 2284 (`arXiv:2312.03439v1`): under all Case 1 hypotheses, the
literal printed identity $[x_{-s}(u), x_{-r}(t)] = x_{r+s}(-N_{sr} t u)$ fails over every
characteristic-zero field `K` (e.g. at $t = u = 1$) because $-r-s \ne r+s$ and $N_{sr} \ne 0$. -/
theorem signedRootSubgroup_comm_neg_case1_printedLine2284_ne {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {r s γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s)
    (h2r : 2 • (scDatum t ht).root r + (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    (h2s : (scDatum t ht).root r + 2 • (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    {K : Type*} [Field K] [CharZero K] :
    iteratedCommutator
        (signedRootSubgroup η ((scDatum t ht).reflectionPerm s s) (1 : K))
        (signedRootSubgroup η ((scDatum t ht).reflectionPerm r r) (1 : K)) 1 ≠
      signedRootSubgroup η γ (((-signedStructureConstant η s r : ℤ) : K) * (1 * 1)) := by
  rw [signedRootSubgroup_comm_neg_case1 η hγ h2r h2s]
  have hne_coeff : ((-signedStructureConstant η s r : ℤ) : K) * (1 * 1) ≠ 0 := by
    have hnsr : signedStructureConstant η s r ≠ 0 :=
      (signedStructureConstant_ne_zero_iff η).mpr ⟨γ, hγ.trans (add_comm _ _)⟩
    simp [hnsr]
  exact signedRootSubgroup_ne_of_ne η (signedRootSubgroup_reflectionPerm_self_ne γ) hne_coeff

/-- §1.3 Case 3 (positive): if $r+s, r+2s \in \Phi$ and $2r+s, r+3s \notin \Phi$, then
$[x_s(u), x_r(t)] = x_{r+s}(N_{sr} t u) x_{r+2s}(-(N_{sr} N_{s,r+s} / 2) t u^2)$ over every
commutative ring `R`. -/
theorem signedRootSubgroup_comm_case3 {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {r s γ δ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s)
    (hδ : (scDatum t ht).root δ = (scDatum t ht).root r + 2 • (scDatum t ht).root s)
    (h3s : (scDatum t ht).root r + 3 • (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    (h2r : 2 • (scDatum t ht).root r + (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    {R : Type*} [CommRing R] (u tParam : R) :
    iteratedCommutator (signedRootSubgroup η s u) (signedRootSubgroup η r tParam) 1 =
      signedRootSubgroup η γ ((signedStructureConstant η s r : R) * (tParam * u)) *
        signedRootSubgroup η δ
          (((-(signedStructureConstant η s r * signedStructureConstant η s γ) / 2 : ℤ) : R) *
            (tParam * u ^ 2)) := by
  have hγ' : (scDatum t ht).root γ = (scDatum t ht).root s + (scDatum t ht).root r :=
    hγ.trans (add_comm _ _)
  have hδ' : (scDatum t ht).root δ = 2 • (scDatum t ht).root s + (scDatum t ht).root r :=
    hδ.trans (add_comm _ _)
  rw [iteratedCommutator_one_signedRootSubgroup_eq_commutatorElement,
    (scChev t ht).commutatorElement_rootSubgroup_of_root_eq_two_nsmul_add hγ' hδ'
      (by simpa [add_comm] using h3s) (by simpa [add_comm] using h2r),
    rootSubgroupPoints_eq_signedRootSubgroup η γ, rootSubgroupPoints_eq_signedRootSubgroup η δ]
  refine congr_arg₂ (· * ·) ?_ ?_
  · rw [signedStructureConstant_of_root_eq_add η hγ']
    congr 1; push_cast; ring
  · have hdvd : 2 ∣ t.structureConstant ht s r * t.structureConstant ht s γ :=
      two_dvd_structureConstant_mul_structureConstant hγ'
    have hδ_add : (scDatum t ht).root δ = (scDatum t ht).root s + (scDatum t ht).root γ := by
      rw [hδ, hγ]; module
    rw [signedStructureConstant_of_root_eq_add η hγ',
      signedStructureConstant_of_root_eq_add η hδ_add]
    have hmul :
        ((η.sign s : ℤ) * (η.sign r : ℤ) * (η.sign γ : ℤ) * t.structureConstant ht s r) *
          ((η.sign s : ℤ) * (η.sign γ : ℤ) * (η.sign δ : ℤ) * t.structureConstant ht s γ) =
        (t.structureConstant ht s r * t.structureConstant ht s γ) *
          ((η.sign r : ℤ) * (η.sign δ : ℤ) *
            (((η.sign s : ℤ) * (η.sign s : ℤ)) * ((η.sign γ : ℤ) * (η.sign γ : ℤ)))) := by ring
    rw [hmul, units_val_sq (η.sign s), units_val_sq (η.sign γ),
      mul_one, mul_one, int_neg_mul_ediv_two hdvd]
    congr 1; push_cast
    have hs2 : ((η.sign s : ℤ) : R) * ((η.sign s : ℤ) : R) = 1 := units_int_cast_sq (η.sign s)
    calc
      ((η.sign δ : ℤ) : R) *
          (((t.structureConstant ht s r * t.structureConstant ht s γ / 2 : ℤ) : R) *
            ((-((η.sign s : ℤ) : R) * u) ^ 2 * (-((η.sign r : ℤ) : R) * tParam))) =
        (-(t.structureConstant ht s r * t.structureConstant ht s γ / 2 : ℤ) : R) *
          ((η.sign r : ℤ) : R) * ((η.sign δ : ℤ) : R) *
          (((η.sign s : ℤ) : R) * ((η.sign s : ℤ) : R)) * (tParam * u ^ 2) := by ring
      _ = _ := by rw [hs2, mul_one]; ring

/-- §1.3 Case 3 (negative): if $r+s, r+2s \in \Phi$ and $2r+s, r+3s \notin \Phi$, then
$[x_{-s}(u), x_{-r}(t)] = x_{-r-s}(-N_{sr} t u) x_{-r-2s}(-(N_{sr} N_{s,r+s} / 2) t u^2)$ over
every commutative ring `R`. -/
theorem signedRootSubgroup_comm_neg_case3 {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {r s γ δ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s)
    (hδ : (scDatum t ht).root δ = (scDatum t ht).root r + 2 • (scDatum t ht).root s)
    (h3s : (scDatum t ht).root r + 3 • (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    (h2r : 2 • (scDatum t ht).root r + (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    {R : Type*} [CommRing R] (u tParam : R) :
    iteratedCommutator
        (signedRootSubgroup η ((scDatum t ht).reflectionPerm s s) u)
        (signedRootSubgroup η ((scDatum t ht).reflectionPerm r r) tParam) 1 =
      signedRootSubgroup η ((scDatum t ht).reflectionPerm γ γ)
          (((-signedStructureConstant η s r : ℤ) : R) * (tParam * u)) *
        signedRootSubgroup η ((scDatum t ht).reflectionPerm δ δ)
          (((-(signedStructureConstant η s r * signedStructureConstant η s γ) / 2 : ℤ) : R) *
            (tParam * u ^ 2)) := by
  have hδ' : (scDatum t ht).root ((scDatum t ht).reflectionPerm δ δ) =
      (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
        2 • (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) := by
    simpa only [one_nsmul] using
      root_neg_nsmul_add_eq (a := 1) (b := 2) (by simpa only [one_nsmul] using hδ)
  have h3s' : (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
      3 • (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) ∉
      Set.range (scDatum t ht).root := by
    simpa only [one_nsmul] using
      root_neg_nsmul_add_notMem (a := 1) (b := 3) (by simpa only [one_nsmul] using h3s)
  have h2r' : 2 • (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
      (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) ∉
      Set.range (scDatum t ht).root := by
    simpa only [one_nsmul] using
      root_neg_nsmul_add_notMem (a := 2) (b := 1) (by simpa only [one_nsmul] using h2r)
  rw [signedRootSubgroup_comm_case3 η (root_neg_add_eq hγ) hδ' h3s' h2r',
    signedStructureConstant_reflectionPerm_self, signedStructureConstant_reflectionPerm_self]
  simp

/-- §1.3 Case 2 (positive): if $r+s, 2r+s \in \Phi$ and $3r+s, r+2s, 3r+2s \notin \Phi$, then
$[x_s(u), x_r(t)] = x_{r+s}(N_{sr} t u) x_{2r+s}(-(N_{sr} N_{r,r+s} / 2) t^2 u)$ over every
commutative ring `R`. -/
theorem signedRootSubgroup_comm_case2 {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {r s γ δ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s)
    (hδ : (scDatum t ht).root δ = 2 • (scDatum t ht).root r + (scDatum t ht).root s)
    (h3r : 3 • (scDatum t ht).root r + (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    (h2s : (scDatum t ht).root r + 2 • (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    (h3r2s : 3 • (scDatum t ht).root r + 2 • (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    {R : Type*} [CommRing R] (u tParam : R) :
    iteratedCommutator (signedRootSubgroup η s u) (signedRootSubgroup η r tParam) 1 =
      signedRootSubgroup η γ ((signedStructureConstant η s r : R) * (tParam * u)) *
        signedRootSubgroup η δ
          (((-(signedStructureConstant η s r * signedStructureConstant η r γ) / 2 : ℤ) : R) *
            (tParam ^ 2 * u)) := by
  have hswap : iteratedCommutator (signedRootSubgroup η s u) (signedRootSubgroup η r tParam) 1 =
      (iteratedCommutator (signedRootSubgroup η r tParam) (signedRootSubgroup η s u) 1)⁻¹ := by
    simp only [iteratedCommutator_one]; group
  have hγ' : (scDatum t ht).root γ = (scDatum t ht).root s + (scDatum t ht).root r :=
    hγ.trans (add_comm _ _)
  have hδ' : (scDatum t ht).root δ = (scDatum t ht).root s + 2 • (scDatum t ht).root r :=
    hδ.trans (add_comm _ _)
  have h3r' : (scDatum t ht).root s + 3 • (scDatum t ht).root r ∉
      Set.range (scDatum t ht).root := by
    simpa [add_comm] using h3r
  have h2s' : 2 • (scDatum t ht).root s + (scDatum t ht).root r ∉
      Set.range (scDatum t ht).root := by
    simpa [add_comm] using h2s
  have hnotmem : (scDatum t ht).root γ + (scDatum t ht).root δ ∉
      Set.range (scDatum t ht).root := by
    have hsum : (scDatum t ht).root γ + (scDatum t ht).root δ =
        3 • (scDatum t ht).root r + 2 • (scDatum t ht).root s := by rw [hγ, hδ]; module
    rw [hsum]; exact h3r2s
  have hne0 : (scDatum t ht).root γ + (scDatum t ht).root δ ≠ 0 := by
    have : (scDatum t ht).IsReduced := t.isReduced_simplyConnectedRootDatum ht
    have hlin := (scDatum t ht).linearIndependent_of_add_mem_range_root' ⟨γ, hγ⟩
    intro hz
    have heq : (3 : ℤ) • (scDatum t ht).root r + (2 : ℤ) • (scDatum t ht).root s = 0 := by
      rw [hγ, hδ] at hz; linear_combination hz
    have hpair := (LinearIndependent.pair_iff.mp hlin) 3 2 heq
    omega
  have hcomm_γδ : Commute
      (signedRootSubgroup η γ ((signedStructureConstant η r s : R) * (u * tParam)))
      (signedRootSubgroup η δ
        (((-(signedStructureConstant η r s * signedStructureConstant η r γ) / 2 : ℤ) : R) *
          (u * tParam ^ 2))) := by
    simp only [signedRootSubgroup_def]
    exact (scChev t ht).commute_rootSubgroup hnotmem hne0 R _ _
  rw [hswap, signedRootSubgroup_comm_case3 η hγ' hδ' h3r' h2s', mul_inv_rev,
    ← hcomm_γδ.inv_left.inv_right.eq, ← signedRootSubgroup_neg, ← signedRootSubgroup_neg]
  refine congr_arg₂ (· * ·) ?_ ?_
  · rw [signedStructureConstant_skew η s r]; congr 1; push_cast; ring
  · have hdvd : 2 ∣ signedStructureConstant η s r * signedStructureConstant η r γ := by
      rw [signedStructureConstant_skew η r s, neg_mul, dvd_neg]
      exact two_dvd_signedStructureConstant_mul η hγ
    have hdiv : -(signedStructureConstant η s r * signedStructureConstant η r γ / 2) =
        -(signedStructureConstant η s r * signedStructureConstant η r γ) / 2 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, show -(2 * q) = 2 * (-q) by ring, Int.mul_ediv_cancel_left q (by decide),
        Int.mul_ediv_cancel_left (-q) (by decide)]
    rw [signedStructureConstant_skew η s r, neg_mul, neg_neg]
    congr 1
    rw [← hdiv, Int.cast_neg]
    ring

/-- §1.3 Case 2 (negative): if $r+s, 2r+s \in \Phi$ and $3r+s, r+2s, 3r+2s \notin \Phi$, then
$[x_{-s}(u), x_{-r}(t)] = x_{-r-s}(-N_{sr} t u) x_{-2r-s}(-(N_{sr} N_{r,r+s} / 2) t^2 u)$ over
every commutative ring `R`. -/
theorem signedRootSubgroup_comm_neg_case2 {t : DynkinType} {ht : t.Valid}
    (η : ChevalleySignChoice t ht) {r s γ δ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root r + (scDatum t ht).root s)
    (hδ : (scDatum t ht).root δ = 2 • (scDatum t ht).root r + (scDatum t ht).root s)
    (h3r : 3 • (scDatum t ht).root r + (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    (h2s : (scDatum t ht).root r + 2 • (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    (h3r2s : 3 • (scDatum t ht).root r + 2 • (scDatum t ht).root s ∉ Set.range (scDatum t ht).root)
    {R : Type*} [CommRing R] (u tParam : R) :
    iteratedCommutator
        (signedRootSubgroup η ((scDatum t ht).reflectionPerm s s) u)
        (signedRootSubgroup η ((scDatum t ht).reflectionPerm r r) tParam) 1 =
      signedRootSubgroup η ((scDatum t ht).reflectionPerm γ γ)
          (((-signedStructureConstant η s r : ℤ) : R) * (tParam * u)) *
        signedRootSubgroup η ((scDatum t ht).reflectionPerm δ δ)
          (((-(signedStructureConstant η s r * signedStructureConstant η r γ) / 2 : ℤ) : R) *
            (tParam ^ 2 * u)) := by
  have hδ' : (scDatum t ht).root ((scDatum t ht).reflectionPerm δ δ) =
      2 • (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
        (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) := by
    simpa only [one_nsmul] using
      root_neg_nsmul_add_eq (a := 2) (b := 1) (by simpa only [one_nsmul] using hδ)
  have h3r' : 3 • (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
      (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) ∉
      Set.range (scDatum t ht).root := by
    simpa only [one_nsmul] using
      root_neg_nsmul_add_notMem (a := 3) (b := 1) (by simpa only [one_nsmul] using h3r)
  have h2s' : (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
      2 • (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) ∉
      Set.range (scDatum t ht).root := by
    simpa only [one_nsmul] using
      root_neg_nsmul_add_notMem (a := 1) (b := 2) (by simpa only [one_nsmul] using h2s)
  have h3r2s' : 3 • (scDatum t ht).root ((scDatum t ht).reflectionPerm r r) +
      2 • (scDatum t ht).root ((scDatum t ht).reflectionPerm s s) ∉
      Set.range (scDatum t ht).root :=
    root_neg_nsmul_add_notMem (a := 3) (b := 2) h3r2s
  rw [signedRootSubgroup_comm_case2 η (root_neg_add_eq hγ) hδ' h3r' h2s' h3r2s',
    signedStructureConstant_reflectionPerm_self, signedStructureConstant_reflectionPerm_self]
  simp

/-- Specialized Case 1 Chevalley commutator identity for `f4SignedRootSubgroup` in
`F4.chevalleyGroup valid_F4 R`. -/
theorem f4SignedRootSubgroup_comm_case1 (es : ExtraspecialSigns) {r s γ : Fin 48}
    (hγ : (scDatum .F4 valid_F4).root (f4RootIndex γ) =
      (scDatum .F4 valid_F4).root (f4RootIndex r) +
        (scDatum .F4 valid_F4).root (f4RootIndex s))
    (h2r : 2 • (scDatum .F4 valid_F4).root (f4RootIndex r) +
      (scDatum .F4 valid_F4).root (f4RootIndex s) ∉ Set.range (scDatum .F4 valid_F4).root)
    (h2s : (scDatum .F4 valid_F4).root (f4RootIndex r) +
      2 • (scDatum .F4 valid_F4).root (f4RootIndex s) ∉ Set.range (scDatum .F4 valid_F4).root)
    {R : Type*} [CommRing R] (u tParam : R) :
    iteratedCommutator (f4SignedRootSubgroup es s u) (f4SignedRootSubgroup es r tParam) 1 =
      f4SignedRootSubgroup es γ
        ((signedStructureConstant (f4SignChoice es) (f4RootIndex s) (f4RootIndex r) : R) *
          (tParam * u)) :=
  signedRootSubgroup_comm_case1 (f4SignChoice es) hγ h2r h2s u tParam

/-- Specialized Case 3 Chevalley commutator identity for `f4SignedRootSubgroup` in
`F4.chevalleyGroup valid_F4 R`. -/
theorem f4SignedRootSubgroup_comm_case3 (es : ExtraspecialSigns) {r s γ δ : Fin 48}
    (hγ : (scDatum .F4 valid_F4).root (f4RootIndex γ) =
      (scDatum .F4 valid_F4).root (f4RootIndex r) +
        (scDatum .F4 valid_F4).root (f4RootIndex s))
    (hδ : (scDatum .F4 valid_F4).root (f4RootIndex δ) =
      (scDatum .F4 valid_F4).root (f4RootIndex r) +
        2 • (scDatum .F4 valid_F4).root (f4RootIndex s))
    (h3s : (scDatum .F4 valid_F4).root (f4RootIndex r) +
      3 • (scDatum .F4 valid_F4).root (f4RootIndex s) ∉ Set.range (scDatum .F4 valid_F4).root)
    (h2r : 2 • (scDatum .F4 valid_F4).root (f4RootIndex r) +
      (scDatum .F4 valid_F4).root (f4RootIndex s) ∉ Set.range (scDatum .F4 valid_F4).root)
    {R : Type*} [CommRing R] (u tParam : R) :
    iteratedCommutator (f4SignedRootSubgroup es s u) (f4SignedRootSubgroup es r tParam) 1 =
      f4SignedRootSubgroup es γ
          ((signedStructureConstant (f4SignChoice es) (f4RootIndex s) (f4RootIndex r) : R) *
            (tParam * u)) *
        f4SignedRootSubgroup es δ
          (((-(signedStructureConstant (f4SignChoice es) (f4RootIndex s) (f4RootIndex r) *
            signedStructureConstant (f4SignChoice es) (f4RootIndex s) (f4RootIndex γ)) / 2 : ℤ) :
              R) * (tParam * u ^ 2)) :=
  signedRootSubgroup_comm_case3 (f4SignChoice es) hγ hδ h3s h2r u tParam

/-- Specialized Case 2 Chevalley commutator identity for `f4SignedRootSubgroup` in
`F4.chevalleyGroup valid_F4 R`. -/
theorem f4SignedRootSubgroup_comm_case2 (es : ExtraspecialSigns) {r s γ δ : Fin 48}
    (hγ : (scDatum .F4 valid_F4).root (f4RootIndex γ) =
      (scDatum .F4 valid_F4).root (f4RootIndex r) +
        (scDatum .F4 valid_F4).root (f4RootIndex s))
    (hδ : (scDatum .F4 valid_F4).root (f4RootIndex δ) =
      2 • (scDatum .F4 valid_F4).root (f4RootIndex r) +
        (scDatum .F4 valid_F4).root (f4RootIndex s))
    (h3r : 3 • (scDatum .F4 valid_F4).root (f4RootIndex r) +
      (scDatum .F4 valid_F4).root (f4RootIndex s) ∉ Set.range (scDatum .F4 valid_F4).root)
    (h2s : (scDatum .F4 valid_F4).root (f4RootIndex r) +
      2 • (scDatum .F4 valid_F4).root (f4RootIndex s) ∉ Set.range (scDatum .F4 valid_F4).root)
    (h3r2s : 3 • (scDatum .F4 valid_F4).root (f4RootIndex r) +
      2 • (scDatum .F4 valid_F4).root (f4RootIndex s) ∉ Set.range (scDatum .F4 valid_F4).root)
    {R : Type*} [CommRing R] (u tParam : R) :
    iteratedCommutator (f4SignedRootSubgroup es s u) (f4SignedRootSubgroup es r tParam) 1 =
      f4SignedRootSubgroup es γ
          ((signedStructureConstant (f4SignChoice es) (f4RootIndex s) (f4RootIndex r) : R) *
            (tParam * u)) *
        f4SignedRootSubgroup es δ
          (((-(signedStructureConstant (f4SignChoice es) (f4RootIndex s) (f4RootIndex r) *
            signedStructureConstant (f4SignChoice es) (f4RootIndex r) (f4RootIndex γ)) / 2 : ℤ) :
              R) * (tParam ^ 2 * u)) :=
  signedRootSubgroup_comm_case2 (f4SignChoice es) hγ hδ h3r h2s h3r2s u tParam

end Papers.arxiv_2312_03439
