module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, "Finite normal
   subgroups of strongly verbally closed groups", arXiv:2301.02752,
   https://arxiv.org/abs/2301.02752, DOI: https://doi.org/10.1515/jgth-2023-0015. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Equations.VerballyClosed.Basic
public import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Equations.VerballyClosed.Abelian
import PaperLib.GroupTheory.FiniteAbelian.PGroupApproximation
import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness
import PaperLib.GroupTheory.Presentation.Relative.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Group

/-!
# Finite Normal Subgroups of Strongly Verbally Closed Groups

This module formalizes Section 3.2–3.3 (Approximation Lemma, Lemma 4, the main
finite-normal-subgroup theorem `FinTh`, and Corollaries 1 and 2) of Filipp D. Denissov, *Finite
normal subgroups of strongly verbally closed groups* (`arXiv:2301.02752`, submitted 2023-01-06;
explicit `vN` version suffix absent in `NOTICE`; `main.tex`,
lines 382–515) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_2301_02752`:

* `approxLem_pgroup`: coordinate-approximation subgroup theorem for finite elementary abelian
  $p$-groups (Approximation Lemma).
* `lem4_centralizer_coset_conj_eq`, `lem4_centralizer_mem_conj_eq`: cosets of `C(N)` act
  identically on a normal subgroup `N` by conjugation (Lemma 4).
* `finTh_repaired`: finite-normal-subgroup direct-factor theorem for strongly verbally closed
  groups (Main Theorem of Section 3, guarded by `∀ x : H, IsOfFinOrder x → x ∈ T`, proved for
  arbitrary `H : Type u` without requiring `[Group.FG H]`).
* `cons1_not_isStronglyVerballyClosed_of_fg_nilpotent_nonabelian_torsion`: finitely generated
  nilpotent groups with nonabelian torsion subgroup are not strongly verbally closed (Corollary 1).
* `center_exists_normal_isCompl_iff_exists_isCompl`,
  `cons2_not_isStronglyVerballyClosed_of_finite_center_not_directFactor`: finite groups whose
  center is not a direct factor are not strongly verbally closed (Corollary 2).
* Concrete intended-domain witnesses:
  `finTh_repaired_witness_int_prod_zmod_two`,
  `cons1_witness_int_prod_quaternionGroup_two`,
  `cons2_witness_dihedralGroup_four`,
  `cons2_witness_quaternionGroup_two`.

## Source correspondence

* `main.tex`, Section 3 (lines 382–515):
  - Approximation Lemma (lines 382–389): `approxLem_pgroup`.
  - Lemma 4 (lines 411–413): `lem4_centralizer_coset_conj_eq`, `lem4_centralizer_mem_conj_eq`.
  - Main Theorem (`FinTh`, lines 396–398): `finTh_repaired`.
  - Corollary 1 (`Cons`, lines 500–502):
    `cons1_not_isStronglyVerballyClosed_of_fg_nilpotent_nonabelian_torsion`.
  - Corollary 2 (`Cons2`, lines 508–510):
    `cons2_not_isStronglyVerballyClosed_of_finite_center_not_directFactor`.

## Formalization Notes

* The finite-normal-subgroup theorem (`FinTh`, `main.tex` lines 396–398) requires `T` to contain
  all finite-order elements of `H` (`finTh_repaired`; counterexample on `C₄ × S₃` in
  `Papers/arxiv_2301_02752/FinThCounterexample.lean` and `README.md#formalization-notes`), while
  its proof does not require `[Group.FG H]` or commutativity of `A`.
-/

@[expose] public section

namespace Papers.arxiv_2301_02752

open TauCeti.GroupAlgGeom
open scoped Pointwise

universe u

/-! ### 1. Approximation Lemma and Lemma 4 -/

/-- Coordinate-approximation subgroup theorem for finite elementary abelian `p`-groups: for any
finite elementary abelian `p`-group `C : Type u` (`Nat.Prime p`, `∀ c : C, c ^ p = 1`) and `k : ℕ`,
there exist `t ≥ k` and a diagonally `End C`-invariant subgroup `R ≤ (Fin t → C)` such that:
(1) `R ⊆ ⋃ j, ker (Pi.evalMonoidHom _ j)`,
(2) `R ⊔ Subgroup.pi (J : Set (Fin t)) (fun _ ↦ ⊥) = ⊤` (equivalently pointwise factorization) for
all `J` with `J.card ≤ k`, and
(3) each such `J` enlarges to `J' ⊇ J` with
`IsCompl R (Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ ⊥))` and an integer-matrix retraction `π`
with `π.ker = R`, `π y = y`, and explicit single-coordinate and diagonal evaluation formulas. -/
theorem approxLem_pgroup {p : ℕ} {C : Type u} [CommGroup C] [Finite C]
    (hp : Nat.Prime p) (hC : ∀ c : C, c ^ p = 1) (k : ℕ) :
    ∃ (t : ℕ), k ≤ t ∧ ∃ (R : Subgroup (Fin t → C)),
      (∀ (φ : Monoid.End C) {r : Fin t → C}, r ∈ R → (fun i ↦ φ (r i)) ∈ R) ∧
      ((R : Set (Fin t → C)) ⊆
        ⋃ j : Fin t, ((Pi.evalMonoidHom (fun _ : Fin t ↦ C) j).ker : Set (Fin t → C))) ∧
      (∀ J : Finset (Fin t), J.card ≤ k →
        (R ⊔ Subgroup.pi (J : Set (Fin t)) (fun _ ↦ ⊥) = ⊤ ∧
          ∀ x : Fin t → C, ∃ r ∈ R, ∃ y ∈ Subgroup.pi (J : Set (Fin t)) (fun _ ↦ ⊥),
            r * y = x) ∧
        ∃ J' : Finset (Fin t), J ⊆ J' ∧
          IsCompl R (Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ ⊥)) ∧
          ∃ (π : (Fin t → C) →* Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : Subgroup C)))
            (n : Fin t → Fin t → ℤ),
            π.ker = R ∧
            (∀ y : Subgroup.pi (J' : Set (Fin t)) (fun _ ↦ (⊥ : Subgroup C)), π y = y) ∧
            (∀ (i : Fin t) (c : C) (j : Fin t),
              (π (Pi.mulSingle i c) : Fin t → C) j = if j ∈ J' then 1 else c ^ n i j) ∧
            (∀ (c : C) (j : Fin t),
              (π (fun _ ↦ c) : Fin t → C) j = if j ∈ J' then 1 else c ^ (∑ i : Fin t, n i j))) := by
  obtain ⟨t, hkt, R, hEnd, hzero, happrox⟩ :=
    CommGroup.exists_subgroup_approximation_pGroup hp hC k
  refine ⟨t, hkt, R, hEnd, (Subgroup.subset_iUnion_ker_evalMonoidHom_iff R).mpr hzero,
    fun J hJ ↦ ?_⟩
  obtain ⟨hsup, J', hJJ', hCompl, π, n, hker, hπ_id, hπ_single⟩ := happrox J hJ
  have hdiag := (CommGroup.exists_subgroup_approximation_pGroup_apply_eval π n hπ_single).2.1
  exact ⟨⟨hsup, (Subgroup.mul_eq_univ_of_sup_eq_top R _).mp hsup⟩,
    J', hJJ', hCompl, π, n, hker, hπ_id, hπ_single, hdiag⟩

/-- Element-ratio form of centralizer-coset conjugation invariance: if `N ⊴ G` and
`y⁻¹ * x ∈ C(N)`, then `x` and `y` act identically on `N` by both right and left conjugation. -/
theorem lem4_centralizer_mem_conj_eq {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    {x y : G} (hxy : y⁻¹ * x ∈ Subgroup.centralizer (N : Set G)) :
    ∀ n ∈ N, x⁻¹ * n * x = y⁻¹ * n * y ∧ x * n * x⁻¹ = y * n * y⁻¹ := by
  intro n hn
  set c : G := y⁻¹ * x
  have hx : x = y * c := by simp [c]
  have hcomm : ∀ m ∈ N, c * m = m * c := fun m hm ↦
    (Subgroup.mem_centralizer_iff.mp hxy m hm).symm
  constructor
  · have hyn : y⁻¹ * n * y ∈ N := ‹N.Normal›.conj_mem' n hn y
    calc
      x⁻¹ * n * x = c⁻¹ * (y⁻¹ * n * y) * c := by rw [hx]; group
      _ = c⁻¹ * ((y⁻¹ * n * y) * c) := by group
      _ = c⁻¹ * (c * (y⁻¹ * n * y)) := by rw [← hcomm _ hyn]
      _ = y⁻¹ * n * y := by group
  · calc
      x * n * x⁻¹ = y * (c * n) * c⁻¹ * y⁻¹ := by rw [hx]; group
      _ = y * (n * c) * c⁻¹ * y⁻¹ := by rw [hcomm n hn]
      _ = y * n * y⁻¹ := by group

/-- Coset form of centralizer-coset conjugation invariance: if `N ⊴ G` and
`x • C(N) = y • C(N)`, then `x` and `y` act identically on `N` by both right and left
conjugation. -/
theorem lem4_centralizer_coset_conj_eq {G : Type u} [Group G] (N : Subgroup G) [N.Normal]
    {x y : G}
    (hcoset : x • (Subgroup.centralizer (N : Set G) : Set G) =
      y • (Subgroup.centralizer (N : Set G) : Set G)) :
    ∀ n ∈ N, x⁻¹ * n * x = y⁻¹ * n * y ∧ x * n * x⁻¹ = y * n * y⁻¹ := by
  have hxmem : x ∈ y • (Subgroup.centralizer (N : Set G) : Set G) := by
    rw [← hcoset]
    exact ⟨1, (Subgroup.centralizer (N : Set G)).one_mem, mul_one x⟩
  obtain ⟨c, hc, hcx⟩ := hxmem
  have hxy : y⁻¹ * x ∈ Subgroup.centralizer (N : Set G) := by
    have : y⁻¹ * x = c := by rw [← hcx]; simp
    exact this ▸ hc
  exact lem4_centralizer_mem_conj_eq N hxy

/-! ### 2. Main Theorem of Section 3 (`FinTh`, Repaired) -/

section FinThHelpers

/-- The centralizer of a normal subgroup is normal. -/
private lemma normal_centralizer_of_normal {H : Type u} [Group H] (A : Subgroup H) [A.Normal] :
    (Subgroup.centralizer (A : Set H)).Normal := ⟨fun x hx g ↦
  Subgroup.mem_centralizer_iff.mpr fun a ha ↦ by
    have ha' : g⁻¹ * a * g ∈ A := ‹A.Normal›.conj_mem' a ha g
    have hcomm := Subgroup.mem_centralizer_iff.mp hx (g⁻¹ * a * g) ha'
    calc
      a * (g * x * g⁻¹) = g * ((g⁻¹ * a * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * a * g)) * g⁻¹ := by rw [hcomm]
      _ = g * x * g⁻¹ * a := by group⟩

/-- List-product collapse for a function supported at a single element of a `Nodup` list. -/
private lemma list_map_prod_eq_of_single {α G : Type*} [Group G] {l : List α} (hl : l.Nodup)
    {j : α} (hj : j ∈ l) {g : α → G} (hg : ∀ i, i ≠ j → g i = 1) :
    (l.map g).prod = g j := by
  induction l with
  | nil => simp at hj
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hj with rfl | hjt
    · simp only [List.map_cons, List.prod_cons]
      have ht : (t.map g).prod = 1 :=
        List.prod_eq_one fun y hy ↦ by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
          exact hg i fun heq ↦ hl.1 (heq ▸ hi)
      rw [ht, mul_one]
    · have haj : a ≠ j := fun heq ↦ hl.1 (heq ▸ hjt)
      simp only [List.map_cons, List.prod_cons, hg a haj, one_mul]
      exact ih hl.2 hjt

/-- Coordinatewise `List.finRange` product of `Pi.mulSingle` equals the original tuple in any
(not necessarily commutative) group. -/
private lemma list_prod_mulSingle {G : Type*} [Group G] (t : ℕ) (f : Fin t → G) :
    ((List.finRange t).map (fun i ↦ Pi.mulSingle i (f i))).prod = f := by
  classical
  ext j
  have heval := map_list_prod (Pi.evalMonoidHom (fun _ : Fin t ↦ G) j)
    ((List.finRange t).map fun i ↦ Pi.mulSingle i (f i))
  rw [Pi.evalMonoidHom_apply] at heval
  rw [heval, List.map_map]
  have hsingle : (List.map (fun i ↦ (Pi.mulSingle i (f i) : Fin t → G) j)
      (List.finRange t)).prod = (Pi.mulSingle j (f j) : Fin t → G) j :=
    list_map_prod_eq_of_single (List.nodup_finRange t) (List.mem_finRange j)
      fun i hij ↦ Pi.mulSingle_eq_of_ne (M := fun _ : Fin t ↦ G) hij.symm (f i)
  simpa [Function.comp_def] using hsingle

/-- Splitting `(l.map (fun i ↦ a i * (b i)⁻¹)).prod` when every `b i` is central. -/
private lemma list_map_prod_mul_inv_of_mem_center {α G : Type*} [Group G] (l : List α)
    (a b : α → G) (hb : ∀ i, b i ∈ Subgroup.center G) :
    (l.map fun i ↦ a i * (b i)⁻¹).prod = (l.map a).prod * ((l.map b).prod)⁻¹ := by
  induction l with
  | nil => simp
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hbi : b i ∈ Subgroup.center G := hb i
    have hbinv : (b i)⁻¹ ∈ Subgroup.center G := (Subgroup.center G).inv_mem hbi
    have h1 : (b i)⁻¹ * (t.map a).prod = (t.map a).prod * (b i)⁻¹ :=
      (Subgroup.mem_center_iff.mp hbinv _).symm
    have h2 : (t.map b).prod * b i = b i * (t.map b).prod :=
      Subgroup.mem_center_iff.mp hbi _
    calc
      a i * (b i)⁻¹ * ((t.map a).prod * ((t.map b).prod)⁻¹)
          = a i * ((b i)⁻¹ * (t.map a).prod) * ((t.map b).prod)⁻¹ := by group
      _ = a i * ((t.map a).prod * (b i)⁻¹) * ((t.map b).prod)⁻¹ := by rw [h1]
      _ = a i * (t.map a).prod * ((t.map b).prod * b i)⁻¹ := by group
      _ = a i * (t.map a).prod * (b i * (t.map b).prod)⁻¹ := by rw [h2]

/-- Conjugation by `g : H` restricts to a group endomorphism of `Subgroup.center L` for any normal
subgroup `L ⊴ H`. -/
private def conjCenterHom {H : Type u} [Group H] (L : Subgroup H) [L.Normal] (g : H) :
    Subgroup.center L →* Subgroup.center L where
  toFun z := ⟨MulAut.conjNormal g z.1, Subgroup.mem_center_iff.mpr fun y ↦ by
    have hcomm := Subgroup.mem_center_iff.mp z.2 ((MulAut.conjNormal g).symm y)
    simpa [map_mul] using congrArg (MulAut.conjNormal g) hcomm⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- Step 1 of `finTh_repaired`: assemble prime-wise `H`-equivariant homomorphisms `L →* Z(L)`
injective on `p`-torsion into a single `H`-equivariant homomorphism injective on `Z(L)`, yielding
an `H`-normal complement `D` of `Z(L)` in `L`. -/
private lemma exists_normal_compl_center_of_prime_homs {H : Type u} [Group H]
    (L : Subgroup H) [L.Normal] [Finite L]
    (hprime : ∀ p : ℕ, Nat.Prime p → p ∣ Nat.card (Subgroup.center L) →
      ∃ ψ : L →* Subgroup.center L,
        (∀ (g : H) (x : L), (ψ (MulAut.conjNormal g x) : L) = MulAut.conjNormal g (ψ x : L)) ∧
        (∀ z : Subgroup.center L, z ^ p = 1 → ψ (z : L) = 1 → z = 1)) :
    ∃ D : Subgroup L, D.Normal ∧ (D.map L.subtype).Normal ∧ IsCompl (Subgroup.center L) D := by
  classical
  let _ : CommGroup (Subgroup.center L) := Group.commGroupOfCenterEqTop Subgroup.center_eq_top
  let N : ℕ := Nat.card (Subgroup.center L)
  have hNne : N ≠ 0 := Nat.card_pos.ne'
  let M : ℕ → ℕ := fun p ↦ N / p ^ (N.factorization p)
  choose ψ_raw hψ_raw using fun p : { q : ℕ // q ∈ N.primeFactors } ↦
    hprime p.1 (Nat.prime_of_mem_primeFactors p.2) (Nat.dvd_of_mem_primeFactors p.2)
  let ψ_of : ℕ → (L →* Subgroup.center L) := fun p ↦
    if hp : p ∈ N.primeFactors then ψ_raw ⟨p, hp⟩ else 1
  have hψ_eq : ∀ p (hp : p ∈ N.primeFactors) (g : H) (x : L),
      (ψ_of p (MulAut.conjNormal g x) : L) = MulAut.conjNormal g (ψ_of p x : L) := by
    intro p hp g x
    simp only [ψ_of, hp, dite_true]
    exact (hψ_raw ⟨p, hp⟩).1 g x
  have hψ_inj : ∀ p (hp : p ∈ N.primeFactors) (z : Subgroup.center L),
      z ^ p = 1 → ψ_of p (z : L) = 1 → z = 1 := by
    intro p hp z hzp hz1
    simp only [ψ_of, hp, dite_true] at hz1
    exact (hψ_raw ⟨p, hp⟩).2 z hzp hz1
  let ψ : L →* Subgroup.center L :=
    { toFun := fun x ↦ ∏ q ∈ N.primeFactors, (ψ_of q x) ^ M q
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_pow, Finset.prod_mul_distrib] }
  have hψ_equiv : ∀ (g : H) (x : L),
      (ψ (MulAut.conjNormal g x) : L) = MulAut.conjNormal g (ψ x : L) := by
    intro g x
    have hZeq : ψ (MulAut.conjNormal g x) = conjCenterHom L g (ψ x) := by
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [map_pow]
      congr 1
      exact Subtype.ext (hψ_eq q hq g x)
    exact congrArg Subtype.val hZeq
  have hN_dvd_M : ∀ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors, q ≠ p → N ∣ M q * M p := by
    intro p hp q hq hqp
    have hq_mul : q ^ (N.factorization q) * M q = N :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd N q)
    have hp_mul : p ^ (N.factorization p) * M p = N :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd N p)
    have hcop : Nat.Coprime (q ^ (N.factorization q)) (p ^ (N.factorization p)) :=
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors hp)).mpr hqp).pow _ _
    have hq_dvd_prod : q ^ (N.factorization q) ∣ p ^ (N.factorization p) * M p := by
      rw [hp_mul]; exact Nat.ordProj_dvd N q
    obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_left hq_dvd_prod
    refine ⟨c, ?_⟩
    calc
      M q * M p = M q * (q ^ (N.factorization q) * c) := by rw [hc]
      _ = (q ^ (N.factorization q) * M q) * c := by ring
      _ = N * c := by rw [hq_mul]
  have hψ_inj_Z : Function.Injective (ψ.comp (Subgroup.center L).subtype) := by
    refine (injective_iff_map_eq_one (ψ.comp (Subgroup.center L).subtype)).mpr fun z hz ↦ ?_
    by_contra hz1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hz1)
    have hord_dvd_N : orderOf z ∣ N := orderOf_dvd_iff_pow_eq_one.mpr pow_card_eq_one'
    have hpN : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans hord_dvd_N, hNne⟩
    have hpow_Mp : (ψ (z : L)) ^ M p = (ψ_of p (z : L)) ^ (M p * M p) := by
      change (∏ q ∈ N.primeFactors, (ψ_of q (z : L)) ^ M q) ^ M p = _
      rw [← powMonoidHom_apply (α := Subgroup.center L) (M p), map_prod]
      simp_rw [powMonoidHom_apply, ← pow_mul]
      refine Finset.prod_eq_single p (fun q hq hqp ↦ ?_) (fun hnot ↦ absurd hpN hnot)
      obtain ⟨c, hc⟩ := hN_dvd_M p hpN q hq hqp
      rw [hc, pow_mul, pow_card_eq_one', one_pow]
    have hψp_pow : ψ_of p ((z ^ (M p * M p) : Subgroup.center L) : L) = 1 := by
      have hz' : ψ (z : L) = 1 := hz
      have h1 : (ψ (z : L)) ^ M p = 1 := by rw [hz', one_pow]
      rw [hpow_Mp] at h1
      simpa [map_pow] using h1
    have hord_pos : 0 < orderOf z := orderOf_pos_iff.mpr (isOfFinOrder_of_finite z)
    set k : ℕ := (orderOf z).factorization p
    have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (hp.factorization_pos_of_dvd hord_pos.ne' hpdvd)
    set m : ℕ := orderOf z / p ^ k
    have hord_eq : p ^ k * m = orderOf z := Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf z) p)
    have hpk_split : p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
    let u : Subgroup.center L := (z ^ (M p * M p)) ^ (m * p ^ (k - 1))
    have hu_pow_p : u ^ p = 1 := by
      dsimp only [u]
      rw [← pow_mul, ← pow_mul]
      have hexp : M p * M p * (m * p ^ (k - 1) * p) = orderOf z * (M p * M p) := by
        calc
          M p * M p * (m * p ^ (k - 1) * p) = (p ^ (k - 1) * p * m) * (M p * M p) := by ring
          _ = (p ^ k * m) * (M p * M p) := by rw [hpk_split]
          _ = orderOf z * (M p * M p) := by rw [hord_eq]
      rw [hexp, pow_mul, pow_orderOf_eq_one, one_pow]
    have hu_ker : ψ_of p (u : L) = 1 := by
      have hcoe : (u : L) = ((z ^ (M p * M p) : Subgroup.center L) : L) ^ (m * p ^ (k - 1)) := rfl
      rw [hcoe, map_pow, hψp_pow, one_pow]
    have hord_dvd_u : orderOf z ∣ M p * M p * (m * p ^ (k - 1)) := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul]
      exact hψ_inj p hpN u hu_pow_p hu_ker
    have hm_pos : 0 < m * p ^ (k - 1) := by
      have hm0 : m ≠ 0 := fun hm0 ↦ hord_pos.ne' (by simpa [hm0] using hord_eq.symm)
      exact Nat.mul_pos (Nat.pos_of_ne_zero hm0) (pow_pos hp.pos _)
    have hp_dvd_MM : p ∣ M p * M p := by
      have hord_eq' : orderOf z = p * (m * p ^ (k - 1)) := by
        calc
          orderOf z = p ^ k * m := hord_eq.symm
          _ = (p ^ (k - 1) * p) * m := by rw [hpk_split]
          _ = p * (m * p ^ (k - 1)) := by ring
      rw [hord_eq'] at hord_dvd_u
      exact (Nat.mul_dvd_mul_iff_right hm_pos).mp
        (by simpa [mul_comm, mul_left_comm] using hord_dvd_u)
    have hcop_Mp : Nat.Coprime p (M p) := Nat.coprime_ordCompl hp hNne
    have hp_dvd_Mp : p ∣ M p := (hp.dvd_mul.mp hp_dvd_MM).elim id id
    exact hp.not_dvd_one ((Nat.dvd_gcd dvd_rfl hp_dvd_Mp).trans (by rw [hcop_Mp.gcd_eq_one]))
  let eZ : Subgroup.center L ≃* Subgroup.center L :=
    MulEquiv.ofBijective (ψ.comp (Subgroup.center L).subtype)
      (Finite.injective_iff_bijective.mp hψ_inj_Z)
  let r : L →* Subgroup.center L := eZ.symm.toMonoidHom.comp ψ
  have hr : r.comp (Subgroup.center L).subtype = MonoidHom.id (Subgroup.center L) :=
    MonoidHom.ext fun z ↦ eZ.symm_apply_apply z
  have hker_eq : r.ker = ψ.ker := by ext x; simp [r, MonoidHom.mem_ker]
  refine ⟨ψ.ker, ψ.normal_ker, ⟨fun x hx g ↦ ?_⟩, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Subgroup.mem_map.mp hx
    refine ⟨MulAut.conjNormal g l, ?_, MulAut.conjNormal_apply g l⟩
    change ψ (MulAut.conjNormal g l) = 1
    apply Subtype.ext
    rw [hψ_equiv g l, show (ψ l : L) = 1 from congrArg Subtype.val hl, map_one]
    rfl
  · rw [← hker_eq]
    exact (Subgroup.ker_isComplement'_of_comp_subtype_eq_id hr).isCompl.symm

/-- Step 2 of `finTh_repaired`: for any prime `p`, construct an `H`-equivariant homomorphism
`Φ : L →* Subgroup.center L` that restricts to the identity on `{z ∈ Z(L) | z ^ p = 1}`. -/
private lemma exists_prime_equivariant_hom {H : Type u} [Group H]
    (hsvc : Group.IsStronglyVerballyClosed H)
    (T : Subgroup H) [Finite T]
    (A : Subgroup H) (hAT : A ≤ T)
    (htor : ∀ x : H, IsOfFinOrder x → x ∈ T)
    [(T ⊓ Subgroup.centralizer (A : Set H)).Normal]
    (p : ℕ) (hp : Nat.Prime p) :
    let L : Subgroup H := T ⊓ Subgroup.centralizer (A : Set H)
    ∃ Φ : L →* Subgroup.center L,
      (∀ (g : H) (x : L), (Φ (MulAut.conjNormal g x) : L) = MulAut.conjNormal g (Φ x : L)) ∧
      (∀ z : Subgroup.center L, z ^ p = 1 → Φ (z : L) = 1 → z = 1) := by
  classical
  intro L
  have hL_norm : L.Normal := inferInstance
  have hL_fin : Finite L :=
    Finite.of_injective (fun x : L ↦ (⟨x.1, x.2.1⟩ : T))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → H) h)
  let _ : CommGroup (Subgroup.center L) := Group.commGroupOfCenterEqTop Subgroup.center_eq_top
  let C_sub : Subgroup (Subgroup.center L) :=
    { carrier := { z : Subgroup.center L | z ^ p = 1 }
      one_mem' := one_pow p
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) ^ p = 1
        rw [mul_pow, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ ^ p = 1
        rw [inv_pow, ha, inv_one] }
  have hC_pow : ∀ c : C_sub, c ^ p = 1 := fun c ↦ Subtype.ext c.2
  have hSubT_fin : Finite (Subgroup T) :=
    Finite.of_injective (fun S : Subgroup T ↦ (S : Set T)) SetLike.coe_injective
  let k : ℕ := Nat.card (Subgroup T)
  obtain ⟨t, hkt, R, hR_end, hR_zero_set, hR_approx⟩ := approxLem_pgroup hp hC_pow k
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.card_pos hkt
  have hR_zero : ∀ r ∈ R, ∃ j : Fin t, r j = 1 :=
    (Subgroup.subset_iUnion_ker_evalMonoidHom_iff R).mp hR_zero_set
  let cToL : C_sub →* L := (Subgroup.center L).subtype.comp C_sub.subtype
  let cToH : C_sub →* H := L.subtype.comp cToL
  let conjC (g : H) : Monoid.End C_sub :=
    { toFun := fun c ↦ ⟨conjCenterHom L g c.1, by
        change (conjCenterHom L g c.1) ^ p = 1
        rw [← map_pow, c.2, map_one]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  have hconjC_val : ∀ (g : H) (c : C_sub), cToH (conjC g c) = g * cToH c * g⁻¹ :=
    fun g c ↦ MulAut.conjNormal_apply g (cToL c)
  -- Fibered product `Q` and normal subgroup `R_Q`
  let Q : Subgroup (Fin t → H) := Subgroup.fiberedProduct L t
  let embC : (Fin t → C_sub) →* Q :=
    { toFun := fun f ↦ ⟨fun i ↦ cToH (f i),
        (Subgroup.mem_fiberedProduct_iff L t).mpr fun i j ↦
          L.mul_mem (cToL (f i)).2 (L.inv_mem (cToL (f j)).2)⟩
      map_one' := Subtype.ext (funext fun _ ↦ map_one cToH)
      map_mul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_mul cToH _ _) }
  let R_Q : Subgroup Q := R.map embC
  let C_H : Subgroup H := cToH.range
  have hCH_norm : C_H.Normal := ⟨fun x hx g ↦ by
    obtain ⟨c, rfl⟩ := hx; exact ⟨conjC g c, hconjC_val g c⟩⟩
  have hL_le_centCH : L ≤ Subgroup.centralizer (C_H : Set H) := fun l hl ↦
    Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
      obtain ⟨c, rfl⟩ := hx
      exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp c.1.2 ⟨l, hl⟩)).symm
  have hRQ_norm : R_Q.Normal := ⟨fun x hx q ↦ by
    obtain ⟨r, hr, rfl⟩ := Subgroup.mem_map.mp hx
    let g : H := (q : Fin t → H) ⟨0, ht_pos⟩
    refine ⟨fun i ↦ conjC g (r i), hR_end (conjC g) hr, Subtype.ext (funext fun i ↦ ?_)⟩
    have hgi : g⁻¹ * (q : Fin t → H) i ∈ L := by
      have h1 : g⁻¹ * (q : Fin t → H) i = g⁻¹ * ((q : Fin t → H) i * g⁻¹) * g := by group
      rw [h1]
      exact hL_norm.conj_mem' _ ((Subgroup.mem_fiberedProduct_iff L t).mp q.2 i ⟨0, ht_pos⟩) g
    have hlem4 := (lem4_centralizer_mem_conj_eq C_H (hL_le_centCH hgi) (cToH (r i)) ⟨r i, rfl⟩).2
    simpa [embC, hconjC_val] using hlem4.symm⟩
  -- Quotient `G = Q ⧸ R_Q` in universe `u` and verbally closed diagonal embedding `ι : H →* G`
  let G : Type u := Q ⧸ R_Q
  let π_G : Q →* G := QuotientGroup.mk' R_Q
  let ι : H →* G := π_G.comp (Subgroup.fiberedProduct.diagHom L t)
  have hι_inj : Function.Injective ι := (MonoidHom.ker_eq_bot_iff ι).mp <| by
    rw [eq_bot_iff]
    intro h hh
    obtain ⟨r, hr, hreq⟩ := Subgroup.mem_map.mp ((QuotientGroup.eq_one_iff _).mp hh)
    obtain ⟨j, hj⟩ := hR_zero r hr
    have hcoord := congrFun (congrArg Subtype.val hreq) j
    rw [Subgroup.fiberedProduct.diagHom_apply] at hcoord
    simpa [embC, hj] using hcoord.symm
  have hι_vc : ι.IsVerballyClosed := by
    intro n w h ⟨g, hg⟩
    choose q hq using fun i : Fin n ↦ QuotientGroup.mk'_surjective R_Q (g i)
    have hπ_eval : π_G (FreeGroup.evalWord w q) = π_G (Subgroup.fiberedProduct.diagHom L t h) := by
      rw [FreeGroup.map_evalWord π_G w q, show π_G ∘ q = g from funext hq, hg]; rfl
    have hdiff : (Subgroup.fiberedProduct.diagHom L t h)⁻¹ * FreeGroup.evalWord w q ∈ R_Q := by
      rw [← QuotientGroup.eq_one_iff]
      change π_G _ = 1
      rw [map_mul, map_inv, hπ_eval, inv_mul_cancel]
    obtain ⟨r, hr, hreq⟩ := Subgroup.mem_map.mp hdiff
    obtain ⟨j, hj⟩ := hR_zero r hr
    let proj : Q →* H := (Pi.evalMonoidHom (fun _ : Fin t ↦ H) j).comp Q.subtype
    refine ⟨proj ∘ q, ?_⟩
    have hproj := congrArg proj hreq
    rw [map_mul, map_inv, FreeGroup.map_evalWord proj w q] at hproj
    have hlhs : proj (embC r) = 1 := by simp [proj, embC, hj]
    have hdiag : proj (Subgroup.fiberedProduct.diagHom L t h) = h := by simp [proj]
    rw [hlhs, hdiag] at hproj
    exact (inv_mul_eq_one.mp hproj.symm).symm
  have hι_rac : ι.IsRelAlgebraicallyClosed := hsvc G ι hι_inj hι_vc
  -- Finite system of equations over `Fin t × L` reindexed to `Fin Nvar`
  let Nvar : ℕ := Nat.card (Fin t × L)
  let eVar : Fin t × L ≃ Fin Nvar := Finite.equivFin (Fin t × L)
  let var (i : Fin t) (x : L) : GX H (Fin Nvar) :=
    Monoid.Coprod.inr (FreeGroup.of (eVar (i, x)))
  let coeff (h : H) : GX H (Fin Nvar) := Monoid.Coprod.inl h
  have hAut_fin : Finite (MulAut L) :=
    Finite.of_injective (fun f : MulAut L ↦ (f : L → L)) DFunLike.coe_injective
  let fConj : H → MulAut L := fun g ↦ MulAut.conjNormal g
  have hIm_fin : (Set.range fConj).Finite := Set.toFinite _
  choose rep hrep using fun α : hIm_fin.toFinset ↦ hIm_fin.mem_toFinset.mp α.2
  let S_conj : Finset H := Finset.univ.image rep
  have hS_conj : ∀ g : H, ∃ s ∈ S_conj, MulAut.conjNormal (H := L) s = MulAut.conjNormal g := by
    intro g
    let α : hIm_fin.toFinset := ⟨fConj g, hIm_fin.mem_toFinset.mpr ⟨g, rfl⟩⟩
    exact ⟨rep α, Finset.mem_image_of_mem rep (Finset.mem_univ α), hrep α⟩
  let centL : Subgroup H := T ⊓ Subgroup.centralizer (L : Set H)
  have hcentL_fin : Finite centL :=
    Finite.of_injective (fun x : centL ↦ (⟨x.1, x.2.1⟩ : T))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → H) h)
  let eqMul : Set (GX H (Fin Nvar)) :=
    Set.range fun q : Fin t × L × L ↦
      var q.1 (q.2.1 * q.2.2) * (var q.1 q.2.1 * var q.1 q.2.2)⁻¹
  let eqComm : Set (GX H (Fin Nvar)) :=
    Set.range fun q : { p : Fin t × Fin t // p.1 ≠ p.2 } × L × L ↦
      var q.1.1.1 q.2.1 * var q.1.1.2 q.2.2 * (var q.1.1.2 q.2.2 * var q.1.1.1 q.2.1)⁻¹
  let eqProd : Set (GX H (Fin Nvar)) :=
    Set.range fun x : L ↦
      ((List.finRange t).map (fun i ↦ var i x)).prod * (coeff (x : H))⁻¹
  let eqR : Set (GX H (Fin Nvar)) :=
    Set.range fun r : R ↦
      ((List.finRange t).map (fun i ↦ var i (cToL (r.1 i)))).prod
  let eqCent : Set (GX H (Fin Nvar)) :=
    Set.range fun q : centL × Fin t × L ↦
      coeff (q.1 : H) * var q.2.1 q.2.2 * (var q.2.1 q.2.2 * coeff (q.1 : H))⁻¹
  let eqConj : Set (GX H (Fin Nvar)) :=
    Set.range fun q : S_conj × Fin t × L ↦
      var q.2.1 (MulAut.conjNormal q.1.1 q.2.2) *
        (coeff q.1.1 * var q.2.1 q.2.2 * (coeff q.1.1)⁻¹)⁻¹
  let S : Set (GX H (Fin Nvar)) := eqMul ∪ eqComm ∪ eqProd ∪ eqR ∪ eqCent ∪ eqConj
  have hS_fin : S.Finite :=
    ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _) |>.union (Set.finite_range _)
  let coordEmbed (i : Fin t) : L →* Q :=
    { toFun := fun x ↦ ⟨Pi.mulSingle i (x : H),
        (Subgroup.mem_fiberedProduct_iff L t).mpr fun a b ↦ by
          have hmem : ∀ j : Fin t, (Pi.mulSingle i (x : H) : Fin t → H) j ∈ L := fun j ↦ by
            by_cases hji : j = i
            · subst hji; simp
            · simp [Pi.mulSingle_eq_of_ne hji]
          exact L.mul_mem (hmem a) (L.inv_mem (hmem b))⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by ext j; by_cases h : j = i <;> simp [h]) }
  let vG : Fin Nvar → G := fun idx ↦ π_G (coordEmbed (eVar.symm idx).1 (eVar.symm idx).2)
  have hvG_var : ∀ i x, eval ι vG (var i x) = π_G (coordEmbed i x) := fun i x ↦ by simp [var, vG]
  have hvG_mem : vG ∈ V ι S := by
    rw [mem_V]
    rintro s (((((⟨⟨i, x, y⟩, rfl⟩ | ⟨⟨⟨⟨i, j⟩, hij⟩, x, y⟩, rfl⟩) | ⟨x, rfl⟩) | ⟨r, rfl⟩) |
      ⟨⟨h, i, x⟩, rfl⟩) | ⟨⟨s, i, x⟩, rfl⟩)
    · simp only [map_mul, map_inv, hvG_var, mul_inv_eq_one]
    · simp only [map_mul, map_inv, hvG_var, mul_inv_eq_one]
      rw [← map_mul, ← map_mul]
      congr 1; apply Subtype.ext; ext l
      by_cases hli : l = i
      · subst hli; simp [coordEmbed, Pi.mulSingle_eq_of_ne hij]
      · by_cases hlj : l = j
        · subst hlj; simp [coordEmbed, Pi.mulSingle_eq_of_ne hli]
        · simp [coordEmbed, Pi.mulSingle_eq_of_ne hli, Pi.mulSingle_eq_of_ne hlj]
    · simp only [map_mul, map_inv, map_list_prod, List.map_map, Function.comp_def,
        hvG_var, coeff, eval_inl, mul_inv_eq_one, ι, MonoidHom.comp_apply]
      change (List.map (π_G ∘ fun i ↦ coordEmbed i x) (List.finRange t)).prod = _
      rw [← List.map_map, ← map_list_prod π_G]
      congr 1; apply Subtype.ext
      change Q.subtype _ = _
      rw [map_list_prod Q.subtype, List.map_map]
      ext j
      rw [Subgroup.fiberedProduct.diagHom_apply]
      exact congrFun (list_prod_mulSingle t (fun _ ↦ (x : H))) j
    · simp only [map_list_prod, List.map_map, Function.comp_def, hvG_var]
      change (List.map (π_G ∘ fun i ↦ coordEmbed i (cToL (r.1 i))) (List.finRange t)).prod = 1
      rw [← List.map_map, ← map_list_prod π_G]
      have hprod : ((List.finRange t).map (fun i ↦ coordEmbed i (cToL (r.1 i)))).prod =
          embC r.1 := by
        apply Subtype.ext
        change Q.subtype _ = _
        rw [map_list_prod Q.subtype, List.map_map]
        exact list_prod_mulSingle t (fun i ↦ cToH (r.1 i))
      rw [hprod]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨r.1, r.2, rfl⟩
    · simp only [map_mul, map_inv, hvG_var, coeff, eval_inl, mul_inv_eq_one, ι,
        MonoidHom.comp_apply]
      rw [← map_mul, ← map_mul]
      congr 1; apply Subtype.ext; ext l
      by_cases hli : l = i
      · subst hli
        simp only [Subgroup.coe_mul, Pi.mul_apply, coordEmbed, MonoidHom.coe_mk, OneHom.coe_mk,
          Pi.mulSingle_eq_same]
        rw [Subgroup.fiberedProduct.diagHom_apply]
        exact (Subgroup.mem_centralizer_iff.mp h.2.2 (x : H) x.2).symm
      · simp [coordEmbed, Pi.mulSingle_eq_of_ne hli]
    · simp only [map_mul, map_inv, hvG_var, coeff, eval_inl, mul_inv_eq_one, ι,
        MonoidHom.comp_apply]
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1; apply Subtype.ext; ext l
      by_cases hli : l = i
      · subst hli
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, coordEmbed,
          MonoidHom.coe_mk, OneHom.coe_mk, Pi.mulSingle_eq_same, MulAut.conjNormal_apply]
        rw [Subgroup.fiberedProduct.diagHom_apply]
      · simp [coordEmbed, Pi.mulSingle_eq_of_ne hli]
  -- Extract solution in `H` and construct `rL : Fin t → (L →* L)`
  obtain ⟨vH, hvH⟩ := hι_rac Nvar S hS_fin ⟨vG, hvG_mem⟩
  have hvH_var : ∀ i x, eval (.id H) vH (var i x) = vH (eVar (i, x)) := fun i x ↦ by simp [var]
  have hr₀_mul : ∀ i x y, vH (eVar (i, x * y)) = vH (eVar (i, x)) * vH (eVar (i, y)) := by
    intro i x y
    have h1 := mem_V.mp hvH _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(i, x, y), rfl⟩)))))
    simp only [map_mul, map_inv, hvH_var, mul_inv_eq_one] at h1
    exact h1
  let r₀ (i : Fin t) : L →* H := MonoidHom.mk' (fun x ↦ vH (eVar (i, x))) (hr₀_mul i)
  have hr₀_mem_L : ∀ i x, r₀ i x ∈ L := by
    intro i x
    have hT : r₀ i x ∈ T :=
      htor _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card L, Nat.card_pos, by
        rw [← map_pow, pow_card_eq_one', map_one]⟩)
    have hCA : r₀ i x ∈ Subgroup.centralizer (A : Set H) :=
      Subgroup.mem_centralizer_iff.mpr fun a ha ↦ by
        have ha_centL : a ∈ centL := ⟨hAT ha, Subgroup.mem_centralizer_iff.mpr fun l hl ↦
          (Subgroup.mem_centralizer_iff.mp hl.2 a ha).symm⟩
        have h1 := mem_V.mp hvH _ (Or.inl (Or.inr ⟨(⟨a, ha_centL⟩, i, x), rfl⟩))
        simp only [map_mul, map_inv, hvH_var, coeff, eval_inl, MonoidHom.id_apply,
          mul_inv_eq_one] at h1
        exact h1
    exact ⟨hT, hCA⟩
  let rL (i : Fin t) : L →* L := (r₀ i).codRestrict L (hr₀_mem_L i)
  have hrL_comm : ∀ {i j : Fin t}, i ≠ j → ∀ x y : L, Commute (rL i x) (rL j y) := by
    intro i j hij x y
    apply Subtype.ext
    have h1 := mem_V.mp hvH _
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(⟨(i, j), hij⟩, x, y), rfl⟩)))))
    simp only [map_mul, map_inv, hvH_var, mul_inv_eq_one] at h1
    exact h1
  have hrL_prod : ∀ x : L, ((List.finRange t).map (fun i ↦ rL i x)).prod = x := by
    intro x
    apply Subtype.ext
    change L.subtype _ = _
    rw [map_list_prod L.subtype, List.map_map]
    have h1 := mem_V.mp hvH _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, rfl⟩))))
    simp only [map_mul, map_inv, map_list_prod, List.map_map, Function.comp_def,
      hvH_var, coeff, eval_inl, MonoidHom.id_apply, mul_inv_eq_one] at h1
    exact h1
  have hrL_R : ∀ r ∈ R, ((List.finRange t).map (fun i ↦ rL i (cToL (r i)))).prod = 1 := by
    intro r hr
    apply Subtype.ext
    change L.subtype _ = 1
    rw [map_list_prod L.subtype, List.map_map]
    have h1 := mem_V.mp hvH _ (Or.inl (Or.inl (Or.inr ⟨⟨r, hr⟩, rfl⟩)))
    simp only [map_list_prod, List.map_map, Function.comp_def, hvH_var] at h1
    exact h1
  have hrL_conj : ∀ (g : H) (i : Fin t) (x : L),
      rL i (MulAut.conjNormal g x) = MulAut.conjNormal g (rL i x) := by
    intro g i x
    obtain ⟨s, hs, hsg⟩ := hS_conj g
    rw [← hsg]
    apply Subtype.ext
    rw [MulAut.conjNormal_apply]
    have h1 := mem_V.mp hvH _ (Or.inr ⟨(⟨s, hs⟩, i, x), rfl⟩)
    simp only [map_mul, map_inv, hvH_var, coeff, eval_inl, MonoidHom.id_apply,
      mul_inv_eq_one] at h1
    exact h1
  -- Exclusive coordinate set `J` has `J.card ≤ k`
  let J : Finset (Fin t) :=
    Finset.univ.filter fun i : Fin t ↦ ∀ j : Fin t, j ≠ i → (rL i).range ≠ (rL j).range
  have hJ_card : J.card ≤ k := by
    let rangeInT : J → Subgroup T := fun i ↦ ((rL i.1).range.map L.subtype).subgroupOf T
    have hinj : Function.Injective rangeInT := by
      intro i₁ i₂ heq
      apply Subtype.ext
      by_contra hne
      have hle : ∀ i : Fin t, (rL i).range.map L.subtype ≤ T := fun i _ hx ↦ by
        obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx; exact y.2.1
      have hmap_eq : (rL i₁.1).range.map L.subtype = (rL i₂.1).range.map L.subtype := by
        rw [← Subgroup.map_subgroupOf_eq_of_le (hle i₁.1),
          ← Subgroup.map_subgroupOf_eq_of_le (hle i₂.1)]
        exact congrArg (Subgroup.map T.subtype) heq
      exact (Finset.mem_filter.mp i₁.2).2 i₂.1 (Ne.symm hne)
        (Subgroup.map_injective L.subtype_injective hmap_eq)
    simpa [k] using Nat.card_le_card_of_injective rangeInT hinj
  obtain ⟨_, J', hJJ', _, π, n, hπ_ker, hπ_id, _, hπ_diag⟩ := hR_approx J hJ_card
  have hcent : ∀ j : Fin t, j ∉ J' → ∀ y : L, rL j y ∈ Subgroup.center L := by
    intro j hj y
    have hex : ∃ l : Fin t, l ≠ j ∧ (rL j).range = (rL l).range := by
      simpa [J] using fun h ↦ hj (hJJ' h)
    obtain ⟨l, hlj, hrl⟩ := hex
    rw [Subgroup.mem_center_iff]
    intro x
    rw [← hrL_prod x]
    refine (Commute.list_prod_right _ (rL j y) fun z hz ↦ ?_).symm.eq
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hz
    by_cases hmj : m = j
    · subst hmj
      obtain ⟨x', hx'⟩ := (hrl ▸ (⟨x, rfl⟩ : rL m x ∈ (rL m).range) : rL m x ∈ (rL l).range)
      rw [← hx']
      exact hrL_comm hlj.symm y x'
    · exact hrL_comm (Ne.symm hmj) y x
  let rZ (j : Fin t) : L →* Subgroup.center L :=
    if hj : j ∈ J'ᶜ then (rL j).codRestrict _ (hcent j (Finset.mem_compl.mp hj)) else 1
  let m : Fin t → ℤ := fun j ↦ ∑ i : Fin t, n i j
  let Φ : L →* Subgroup.center L :=
    { toFun := fun x ↦ ∏ j ∈ J'ᶜ, (rZ j x) ^ m j
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_zpow, Finset.prod_mul_distrib] }
  refine ⟨Φ, ?_, ?_⟩
  · intro g x
    have hZeq : Φ (MulAut.conjNormal g x) = conjCenterHom L g (Φ x) := by
      simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk, map_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [map_zpow]
      congr 1
      apply Subtype.ext
      simp only [rZ, hj, dite_true, MonoidHom.codRestrict_apply, conjCenterHom,
        MonoidHom.coe_mk, OneHom.coe_mk]
      exact hrL_conj g j x
    exact congrArg Subtype.val hZeq
  · intro z hzp hΦz
    let c : C_sub := ⟨z, hzp⟩
    let f_diag : Fin t → C_sub := fun _ ↦ c
    let y : Fin t → C_sub := (π f_diag : Fin t → C_sub)
    let r : Fin t → C_sub := f_diag * y⁻¹
    have hrR : r ∈ R := by
      rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv, hπ_id (π f_diag), mul_inv_cancel]
    let a : Fin t → L := fun j ↦ rL j (cToL c)
    let b : Fin t → L := fun j ↦ rL j (cToL (y j))
    have hb_cent : ∀ j : Fin t, b j ∈ Subgroup.center L := fun j ↦ by
      by_cases hj : j ∈ J'
      · have hyj : y j = 1 := by simpa [y, f_diag, hj] using hπ_diag c j
        simp [b, hyj]
      · exact hcent j hj _
    have hsplit : ((List.finRange t).map (fun j ↦ rL j (cToL (r j)))).prod =
        ((List.finRange t).map a).prod * (((List.finRange t).map b).prod)⁻¹ := by
      have hterm : (fun j ↦ rL j (cToL (r j))) = fun j ↦ a j * (b j)⁻¹ := by
        funext j
        change rL j (cToL (c * (y j)⁻¹)) = _
        rw [map_mul, map_inv, map_mul, map_inv]
      rw [hterm]
      exact list_map_prod_mul_inv_of_mem_center (List.finRange t) a b hb_cent
    have hab_eq : ((List.finRange t).map a).prod = ((List.finRange t).map b).prod :=
      mul_inv_eq_one.mp (hsplit.symm.trans (hrL_R r hrR))
    let bZ : Fin t → Subgroup.center L := fun j ↦ if j ∈ J'ᶜ then (rZ j (cToL c)) ^ m j else 1
    have hbZ_coe : ∀ j : Fin t, (bZ j : L) = b j := fun j ↦ by
      by_cases hj : j ∈ J'
      · have hyj : y j = 1 := by simpa [y, f_diag, hj] using hπ_diag c j
        simp [bZ, b, hyj, hj]
      · have hjc : j ∈ J'ᶜ := Finset.mem_compl.mpr hj
        have hyj : y j = c ^ m j := by simpa [y, f_diag, m, hj] using hπ_diag c j
        simp only [bZ, hjc, ite_true, rZ, dite_true, b, hyj, map_zpow]
        rfl
    have hb_eq : ((List.finRange t).map b).prod = (Φ (cToL c) : L) := by
      have h1 : (List.finRange t).map b =
          ((List.finRange t).map bZ).map (Subgroup.center L).subtype := by
        rw [List.map_map]
        exact List.map_congr_left fun j _ ↦ (hbZ_coe j).symm
      rw [h1, ← map_list_prod (Subgroup.center L).subtype, ← Fin.prod_univ_def]
      apply congrArg Subtype.val
      change ∏ j : Fin t, (if j ∈ J'ᶜ then (rZ j (cToL c)) ^ m j else 1) =
        ∏ j ∈ J'ᶜ, (rZ j (cToL c)) ^ m j
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hz_eq : (z : L) = (Φ (z : L) : L) :=
      (hrL_prod (cToL c)).symm.trans (hab_eq.trans hb_eq)
    exact Subtype.ext (hz_eq.trans (congrArg Subtype.val hΦz))

end FinThHelpers

/-- Direct-factor theorem for finite normal torsion-containing subgroups of strongly verbally
closed groups: let `H : Type u` be a strongly verbally closed group, `T ⊴ H` a finite normal
subgroup containing every finite-order element of `H`, and `A ≤ T` any subgroup normal in `H`. Then
for `L = T ⊓ C_H(A)`, the center `Z(L)` is a direct factor of `L` with a complement `D ⊴ L` that
is also normal in `H`. -/
theorem finTh_repaired {H : Type u} [Group H] (hsvc : Group.IsStronglyVerballyClosed H)
    (T : Subgroup H) [T.Normal] [Finite T]
    (A : Subgroup H) (hAT : A ≤ T) [A.Normal]
    (htor : ∀ x : H, IsOfFinOrder x → x ∈ T) :
    let L : Subgroup H := T ⊓ Subgroup.centralizer (A : Set H)
    ∃ D : Subgroup L, D.Normal ∧ (D.map L.subtype).Normal ∧ IsCompl (Subgroup.center L) D := by
  intro L
  have _ : (Subgroup.centralizer (A : Set H)).Normal := normal_centralizer_of_normal A
  have _ : L.Normal := inferInstance
  have _ : Finite L :=
    Finite.of_injective (fun x : L ↦ (⟨x.1, x.2.1⟩ : T))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : T → H) h)
  exact exists_normal_compl_center_of_prime_homs L fun p hp _ ↦
    exists_prime_equivariant_hom hsvc T A hAT htor p hp

/-! ### 3. Corollaries 1 and 2 (`Cons`, `Cons2`) -/

/-- Transport of a normal complement of the center across a group isomorphism. -/
private lemma exists_normal_isCompl_center_of_mulEquiv {L K : Type u} [Group L] [Group K]
    (e : L ≃* K) (hL : ∃ D : Subgroup L, D.Normal ∧ IsCompl (Subgroup.center L) D) :
    ∃ D' : Subgroup K, D'.Normal ∧ IsCompl (Subgroup.center K) D' := by
  obtain ⟨D, hDnorm, hCompl⟩ := hL
  refine ⟨D.map e.toMonoidHom, ⟨fun x hx g ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨l, rfl⟩ := e.surjective g
    exact ⟨l * d * l⁻¹, hDnorm.conj_mem d hd l, by simp⟩
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hxZ, hxD⟩
    obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp hxD
    have hdZ : d ∈ Subgroup.center L := Subgroup.mem_center_iff.mpr fun u ↦ e.injective <| by
      simpa [map_mul] using Subgroup.mem_center_iff.mp hxZ (e u)
    have hd1 : d = 1 := Subgroup.mem_bot.mp (hCompl.disjoint.le_bot ⟨hdZ, hd⟩)
    simp [hd1]
  · rw [codisjoint_iff_le_sup]
    intro x _
    obtain ⟨l, rfl⟩ := e.surjective x
    have hl : l ∈ (Subgroup.center L : Set L) * (D : Set L) := by
      rw [← Subgroup.normal_mul (Subgroup.center L) D, hCompl.sup_eq_top]
      exact Subgroup.mem_top l
    obtain ⟨z, hz, d, hd, rfl⟩ := Set.mem_mul.mp hl
    rw [map_mul]
    refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right ⟨d, hd, rfl⟩)
    exact Subgroup.mem_center_iff.mpr fun y ↦ by
      obtain ⟨u, rfl⟩ := e.surjective y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz u]

/-- Auxiliary lemma: in a nonabelian nilpotent group, the center admits no normal complement. -/
private lemma not_exists_normal_isCompl_center_of_isNilpotent_of_not_comm {G : Type u} [Group G]
    [Group.IsNilpotent G] (hnc : ¬ IsMulCommutative G) :
    ¬ ∃ D : Subgroup G, D.Normal ∧ IsCompl (Subgroup.center G) D := by
  rintro ⟨D, _, hCompl⟩
  have hDbot : D = ⊥ := by
    by_contra hDne
    exact Group.IsNilpotent.inf_center_ne_bot_of_normal hDne
      (by rw [inf_comm]; exact hCompl.disjoint.eq_bot)
  exact hnc (Subgroup.center_eq_top_iff.mp (by simpa [hDbot] using hCompl.sup_eq_top))

/-- Every finitely generated nilpotent group `H` whose periodic torsion subgroup
`Group.periodicTorsion H` is nonabelian is not strongly verbally closed. -/
theorem cons1_not_isStronglyVerballyClosed_of_fg_nilpotent_nonabelian_torsion
    {H : Type u} [Group H] [Group.FG H] [Group.IsNilpotent H]
    (hT : ¬ IsMulCommutative (Group.periodicTorsion H)) :
    ¬ Group.IsStronglyVerballyClosed H := by
  intro hsvc
  let T : Subgroup H := Group.periodicTorsion H
  have hWF : WellFoundedGT (Subgroup H) := Subgroup.wellFoundedGT_of_fg_of_isNilpotent
  obtain ⟨S, hS_eq, hS_fin⟩ :=
    (Subgroup.fg_iff T).mp (Subgroup.wellFoundedGT_iff_forall_fg.mp hWF T)
  have hsub : S ⊆ T := by rw [← hS_eq]; exact Subgroup.subset_closure
  have _ : Finite T :=
    hS_eq ▸ Group.finite_closure_of_subset_periodicTorsion hS_fin hsub
  let A : Subgroup H := (Subgroup.center T).map T.subtype
  have hAT : A ≤ T := Subgroup.map_subtype_le _
  have _ : A.Normal := ⟨fun x hx g ↦ by
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨MulAut.conjNormal g z, (conjCenterHom T g ⟨z, hz⟩).2, MulAut.conjNormal_apply g z⟩⟩
  have htor : ∀ x : H, IsOfFinOrder x → x ∈ T := fun _ hx ↦ Group.mem_periodicTorsion_iff.mpr hx
  obtain ⟨D, hD_norm, _, hD_compl⟩ := finTh_repaired hsvc T A hAT htor
  let L : Subgroup H := T ⊓ Subgroup.centralizer (A : Set H)
  have hLT : L = T := by
    refine le_antisymm inf_le_left fun t ht ↦ ⟨ht, Subgroup.mem_centralizer_iff.mpr fun a ha ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp ha
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨t, ht⟩)).symm
  exact not_exists_normal_isCompl_center_of_isNilpotent_of_not_comm hT
    (exists_normal_isCompl_center_of_mulEquiv (MulEquiv.subgroupCongr hLT) ⟨D, hD_norm, hD_compl⟩)

/-- Any lattice complement of `Subgroup.center H` is automatically normal in `H`. -/
theorem center_exists_normal_isCompl_iff_exists_isCompl {H : Type u} [Group H] :
    (∃ D : Subgroup H, D.Normal ∧ IsCompl (Subgroup.center H) D) ↔
      ∃ D : Subgroup H, IsCompl (Subgroup.center H) D := by
  refine ⟨fun ⟨D, _, h⟩ ↦ ⟨D, h⟩, fun ⟨D, hCompl⟩ ↦ ⟨D, ⟨fun d hd g ↦ ?_⟩, hCompl⟩⟩
  have hg_mem : g ∈ (Subgroup.center H : Set H) * (D : Set H) := by
    rw [← Subgroup.normal_mul (Subgroup.center H) D, hCompl.sup_eq_top]
    exact Subgroup.mem_top g
  obtain ⟨z, hz, d', hd', rfl⟩ := Set.mem_mul.mp hg_mem
  have hcomm : z * (d' * d * d'⁻¹) = (d' * d * d'⁻¹) * z :=
    (Subgroup.mem_center_iff.mp hz _).symm
  have hconj : (z * d') * d * (z * d')⁻¹ = d' * d * d'⁻¹ := by
    calc
      (z * d') * d * (z * d')⁻¹ = z * (d' * d * d'⁻¹) * z⁻¹ := by group
      _ = (d' * d * d'⁻¹) * z * z⁻¹ := by rw [hcomm]
      _ = d' * d * d'⁻¹ := by group
  rw [hconj]
  exact D.mul_mem (D.mul_mem hd' hd) (D.inv_mem hd')

/-- A finite group whose center is not a direct factor is not strongly verbally closed. -/
theorem cons2_not_isStronglyVerballyClosed_of_finite_center_not_directFactor
    {H : Type u} [Group H] [Finite H]
    (hZ : ¬ ∃ D : Subgroup H, D.Normal ∧ IsCompl (Subgroup.center H) D) :
    ¬ Group.IsStronglyVerballyClosed H := by
  intro hsvc
  obtain ⟨D, hD_norm, _, hD_compl⟩ :=
    finTh_repaired hsvc (⊤ : Subgroup H) (⊥ : Subgroup H) bot_le (fun _ _ ↦ trivial)
  let L : Subgroup H := ⊤ ⊓ Subgroup.centralizer ((⊥ : Subgroup H) : Set H)
  have hLtop : L = ⊤ := eq_top_iff.mpr fun _ _ ↦
    ⟨trivial, Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
      rw [SetLike.mem_coe, Subgroup.mem_bot] at hg; simp [hg]⟩
  exact hZ (exists_normal_isCompl_center_of_mulEquiv
    ((MulEquiv.subgroupCongr hLtop).trans Subgroup.topEquiv) ⟨D, hD_norm, hD_compl⟩)

/-! ### 4. Concrete Intended-Domain Witnesses -/

/-- Positive witness for `finTh_repaired`: on the infinite strongly verbally closed group
`H = Multiplicative ℤ × Multiplicative (ZMod 2)`, the torsion subgroup `T = ⊥.prod ⊤` is finite,
normal, nontrivial, and contains every torsion element of `H`; with `A = ⊥`, `finTh_repaired`
produces an `H`-normal complement of `Z(L)` in `L = T ⊓ C_H(A)`. -/
theorem finTh_repaired_witness_int_prod_zmod_two :
    let H := Multiplicative ℤ × Multiplicative (ZMod 2)
    let T : Subgroup H :=
      (⊥ : Subgroup (Multiplicative ℤ)).prod (⊤ : Subgroup (Multiplicative (ZMod 2)))
    let A : Subgroup H := ⊥
    let L : Subgroup H := T ⊓ Subgroup.centralizer (A : Set H)
    Infinite H ∧ Group.IsStronglyVerballyClosed H ∧
      T.Normal ∧ Finite T ∧ Nontrivial L ∧ (∀ x : H, IsOfFinOrder x → x ∈ T) ∧
      ∃ D : Subgroup L, D.Normal ∧ (D.map L.subtype).Normal ∧ IsCompl (Subgroup.center L) D := by
  let H := Multiplicative ℤ × Multiplicative (ZMod 2)
  let T : Subgroup H :=
    (⊥ : Subgroup (Multiplicative ℤ)).prod (⊤ : Subgroup (Multiplicative (ZMod 2)))
  let A : Subgroup H := ⊥
  let L : Subgroup H := T ⊓ Subgroup.centralizer (A : Set H)
  have hH_svc : Group.IsStronglyVerballyClosed H := CommGroup.isStronglyVerballyClosed H
  have hT_fin : Finite T :=
    Finite.of_injective (fun x : T ↦ x.1.2) fun x y h ↦ Subtype.ext <|
      Prod.ext (by rw [Subgroup.mem_bot.mp x.2.1, Subgroup.mem_bot.mp y.2.1]) h
  have htor : ∀ x : H, IsOfFinOrder x → x ∈ T := fun x hx ↦ by
    obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    refine ⟨Subgroup.mem_bot.mpr ?_, trivial⟩
    have h1 : x.1 ^ n = 1 := congrArg Prod.fst hxn
    have h2 : n • Multiplicative.toAdd x.1 = 0 := by
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd h1
    rw [nsmul_eq_mul, mul_eq_zero] at h2
    exact Multiplicative.toAdd.injective (h2.resolve_left (Nat.cast_ne_zero.mpr hn.ne'))
  have hL_nt : Nontrivial L := by
    refine ⟨⟨(1, Multiplicative.ofAdd (1 : ZMod 2)), ⟨⟨rfl, trivial⟩, ?_⟩⟩, 1, ?_⟩
    · exact Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
        rw [SetLike.mem_coe, Subgroup.mem_bot] at hg; simp [hg]
    · intro h
      exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun u : L ↦ Multiplicative.toAdd u.1.2) h)
  exact ⟨inferInstance, hH_svc, inferInstance, hT_fin, hL_nt, htor,
    finTh_repaired hH_svc T A bot_le htor⟩

/-- Concrete infinite nonabelian witness: `Multiplicative ℤ × QuaternionGroup 2` is finitely
generated, nilpotent, infinite, nonabelian, has nonabelian torsion subgroup, and is not strongly
verbally closed. -/
theorem cons1_witness_int_prod_quaternionGroup_two :
    let G := Multiplicative ℤ × QuaternionGroup 2
    Group.FG G ∧ Group.IsNilpotent G ∧ Infinite G ∧ ¬ IsMulCommutative G ∧
      (∀ [Group.IsNilpotent G], ¬ IsMulCommutative (Group.periodicTorsion G)) ∧
      ¬ Group.IsStronglyVerballyClosed G := by
  classical
  let G := Multiplicative ℤ × QuaternionGroup 2
  have _ : Group.IsNilpotent (QuaternionGroup 2) := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; decide
    exact (IsPGroup.of_card hcard).isNilpotent
  have hG_nil : Group.IsNilpotent G := inferInstance
  have hG_fg : Group.FG G := by
    rw [Group.fg_iff]
    let S : Finset G :=
      insert (Multiplicative.ofAdd (1 : ℤ), (1 : QuaternionGroup 2))
        (Finset.univ.image fun q : QuaternionGroup 2 ↦ ((1 : Multiplicative ℤ), q))
    refine ⟨(S : Set G), eq_top_iff.mpr fun ⟨a, q⟩ _ ↦ ?_, S.finite_toSet⟩
    have ha_mem : (a, (1 : QuaternionGroup 2)) ∈ Subgroup.closure (S : Set G) := by
      have hgen : (Multiplicative.ofAdd (1 : ℤ), (1 : QuaternionGroup 2)) ∈
          Subgroup.closure (S : Set G) := Subgroup.subset_closure (by simp [S])
      have hpow := (Subgroup.closure (S : Set G)).zpow_mem hgen (Multiplicative.toAdd a)
      have heq : (Multiplicative.ofAdd (1 : ℤ), (1 : QuaternionGroup 2)) ^
          Multiplicative.toAdd a = (a, (1 : QuaternionGroup 2)) := by
        ext
        · change Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd a = a
          exact Multiplicative.toAdd.injective (by simp)
        · simp
      exact heq ▸ hpow
    have hq_mem : ((1 : Multiplicative ℤ), q) ∈ Subgroup.closure (S : Set G) :=
      Subgroup.subset_closure (by simp [S])
    rw [show (a, q) = (a, (1 : QuaternionGroup 2)) * ((1 : Multiplicative ℤ), q) by ext <;> simp]
    exact (Subgroup.closure (S : Set G)).mul_mem ha_mem hq_mem
  have hnc_Q : QuaternionGroup.a (n := 2) 1 * QuaternionGroup.xa (n := 2) 0 ≠
      QuaternionGroup.xa (n := 2) 0 * QuaternionGroup.a (n := 2) 1 := by decide
  have hnc_G : ¬ IsMulCommutative G := fun hc ↦ hnc_Q <| congrArg Prod.snd
    (hc.is_comm.comm (1, QuaternionGroup.a (n := 2) 1) (1, QuaternionGroup.xa (n := 2) 0))
  have hnc_T : ∀ [Group.IsNilpotent G], ¬ IsMulCommutative (Group.periodicTorsion G) := by
    intro _ hc
    have hmem_tor : ∀ q : QuaternionGroup 2,
        ((1 : Multiplicative ℤ), q) ∈ Group.periodicTorsion G := fun q ↦
      Group.mem_periodicTorsion_iff.mpr <|
        isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card (QuaternionGroup 2), Nat.card_pos, by
          ext
          · simp
          · exact pow_card_eq_one'⟩
    have hcomm := hc.is_comm.comm
      ⟨(1, QuaternionGroup.a (n := 2) 1), hmem_tor (QuaternionGroup.a (n := 2) 1)⟩
      ⟨(1, QuaternionGroup.xa (n := 2) 0), hmem_tor (QuaternionGroup.xa (n := 2) 0)⟩
    exact hnc_Q (congrArg (fun z : Group.periodicTorsion G ↦ z.1.2) hcomm)
  exact ⟨hG_fg, hG_nil, inferInstance, hnc_G, hnc_T,
    cons1_not_isStronglyVerballyClosed_of_fg_nilpotent_nonabelian_torsion hnc_T⟩

/-- Concrete finite witness: `DihedralGroup 4` is finite, nontrivial, its center is not a direct
factor, and it is not strongly verbally closed. -/
theorem cons2_witness_dihedralGroup_four :
    Finite (DihedralGroup 4) ∧ Nontrivial (DihedralGroup 4) ∧
      (¬ ∃ D : Subgroup (DihedralGroup 4), D.Normal ∧
        IsCompl (Subgroup.center (DihedralGroup 4)) D) ∧
      ¬ Group.IsStronglyVerballyClosed (DihedralGroup 4) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]; decide
  have _ : Group.IsNilpotent (DihedralGroup 4) := (IsPGroup.of_card hcard).isNilpotent
  have hnc : ¬ IsMulCommutative (DihedralGroup 4) := fun hc ↦
    (by decide : DihedralGroup.r (n := 4) 1 * DihedralGroup.sr (n := 4) 0 ≠
      DihedralGroup.sr (n := 4) 0 * DihedralGroup.r (n := 4) 1) (hc.is_comm.comm _ _)
  have hZ : ¬ ∃ D : Subgroup (DihedralGroup 4),
      D.Normal ∧ IsCompl (Subgroup.center (DihedralGroup 4)) D :=
    not_exists_normal_isCompl_center_of_isNilpotent_of_not_comm hnc
  exact ⟨inferInstance, inferInstance, hZ,
    cons2_not_isStronglyVerballyClosed_of_finite_center_not_directFactor hZ⟩

/-- Concrete finite witness: `QuaternionGroup 2` is finite, nontrivial, its center is not a direct
factor, and it is not strongly verbally closed. -/
theorem cons2_witness_quaternionGroup_two :
    Finite (QuaternionGroup 2) ∧ Nontrivial (QuaternionGroup 2) ∧
      (¬ ∃ D : Subgroup (QuaternionGroup 2), D.Normal ∧
        IsCompl (Subgroup.center (QuaternionGroup 2)) D) ∧
      ¬ Group.IsStronglyVerballyClosed (QuaternionGroup 2) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; decide
  have _ : Group.IsNilpotent (QuaternionGroup 2) := (IsPGroup.of_card hcard).isNilpotent
  have hnc : ¬ IsMulCommutative (QuaternionGroup 2) := fun hc ↦
    (by decide : QuaternionGroup.a (n := 2) 1 * QuaternionGroup.xa (n := 2) 0 ≠
      QuaternionGroup.xa (n := 2) 0 * QuaternionGroup.a (n := 2) 1) (hc.is_comm.comm _ _)
  have hZ : ¬ ∃ D : Subgroup (QuaternionGroup 2),
      D.Normal ∧ IsCompl (Subgroup.center (QuaternionGroup 2)) D :=
    not_exists_normal_isCompl_center_of_isNilpotent_of_not_comm hnc
  exact ⟨inferInstance, inferInstance, hZ,
    cons2_not_isStronglyVerballyClosed_of_finite_center_not_directFactor hZ⟩

end Papers.arxiv_2301_02752
