module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Algebra.DifferentialGraded.Commutative
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Exterior-Algebra Commutative Differential Graded Algebra Builders

This module constructs the canonical $\mathbb{Z}$-graded commutative algebra structure on
`ExteriorAlgebra K (Fin m → K)`, its standard subset basis indexed by `Finset (Fin m)`, and a
universal twisted-derivation constructor turning any assignment of degree-$2$ differentials on the
generators whose second differentials vanish into a `TauCeti.IsCommDGAlgebra`.

## Main declarations

* `Papers.arxiv_2304_10296.degOneGrading`: canonical $\mathbb{Z}$-grading on
  `ExteriorAlgebra K (Fin m → K)` placing `⋀[K]^p (Fin m → K)` in degree `p : ℕ` and `⊥` in
  negative degrees.
* `Papers.arxiv_2304_10296.instGradedAlgebraDegOneGrading`,
  `Papers.arxiv_2304_10296.instIsGradedCommutativeDegOneGrading`: graded algebra and Koszul
  graded-commutativity instances on `degOneGrading`.
* `Papers.arxiv_2304_10296.extGen`, `Papers.arxiv_2304_10296.stdExteriorBasis`: standard
  degree-$1$ generators $\eta_i$ and subset basis of `ExteriorAlgebra K (Fin m → K)`.
* `Papers.arxiv_2304_10296.degOneExteriorDiff`,
  `Papers.arxiv_2304_10296.isCommDGAlgebra_degOneExterior`: universal differential construction
  on `ExteriorAlgebra K (Fin m → K)` from generator images in degree $2$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum Finset

namespace Papers.arxiv_2304_10296

section DegOneExterior

variable (K : Type*) [CommRing K] (m : ℕ)

/-- Canonical `ℤ`-grading on `ExteriorAlgebra K (Fin m → K)` placing `⋀[K]^(p.toNat) (Fin m → K)`
in non-negative degree `p : ℤ` and `⊥` in negative degrees. -/
def degOneGrading (p : ℤ) : Submodule K (ExteriorAlgebra K (Fin m → K)) :=
  if 0 ≤ p then ⋀[K]^(p.toNat) (Fin m → K) else ⊥

/-- Unfolding lemma for `degOneGrading` at non-negative degrees. -/
@[simp]
theorem degOneGrading_of_nonneg {p : ℤ} (hp : 0 ≤ p) :
    degOneGrading K m p = ⋀[K]^(p.toNat) (Fin m → K) := by
  simp [degOneGrading, hp]

/-- Unfolding lemma for `degOneGrading` at negative degrees. -/
@[simp]
theorem degOneGrading_of_neg {p : ℤ} (hp : p < 0) :
    degOneGrading K m p = ⊥ := by
  simp [degOneGrading, not_le.mpr hp]

private lemma degOneGrading_natCast (n : ℕ) :
    degOneGrading K m (n : ℤ) = ⋀[K]^n (Fin m → K) := by
  simp

private lemma degOneGrading_one_mem :
    (1 : ExteriorAlgebra K (Fin m → K)) ∈ degOneGrading K m 0 := by
  rw [degOneGrading_of_nonneg K m le_rfl]
  exact SetLike.one_mem_graded (fun n : ℕ ↦ ⋀[K]^n (Fin m → K))

private lemma degOneGrading_mul_mem {i j : ℤ} {a b : ExteriorAlgebra K (Fin m → K)}
    (ha : a ∈ degOneGrading K m i) (hb : b ∈ degOneGrading K m j) :
    a * b ∈ degOneGrading K m (i + j) := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · rw [degOneGrading_of_nonneg K m hi] at ha
      rw [degOneGrading_of_nonneg K m hj] at hb
      rw [degOneGrading_of_nonneg K m (by omega), Int.toNat_add hi hj]
      exact SetLike.mul_mem_graded ha hb
    · push Not at hj
      rw [degOneGrading_of_neg K m hj, Submodule.mem_bot] at hb
      simp [hb]
  · push Not at hi
    rw [degOneGrading_of_neg K m hi, Submodule.mem_bot] at ha
    simp [ha]

/-- `SetLike.GradedMonoid` instance for `degOneGrading K m`. -/
instance instGradedMonoidDegOneGrading : SetLike.GradedMonoid (degOneGrading K m) where
  one_mem := degOneGrading_one_mem K m
  mul_mem _ _ _ _ ha hb := degOneGrading_mul_mem K m ha hb

/-- Every `ExteriorAlgebra.ι K v` lies in degree `1` of `degOneGrading K m`. -/
theorem ι_mem_degOneGrading_one (v : Fin m → K) :
    ExteriorAlgebra.ι K v ∈ degOneGrading K m 1 := by
  rw [degOneGrading_of_nonneg K m (by omega)]
  simpa only [Int.toNat_one, pow_one] using LinearMap.mem_range_self _ v

/-- Canonical algebra homomorphism lifting `ExteriorAlgebra.ι` into `⨁ p : ℤ, degOneGrading K m p`.
-/
noncomputable def degOneGradingLiftι :
    ExteriorAlgebra K (Fin m → K) →ₐ[K] ⨁ p : ℤ, ↥(degOneGrading K m p) :=
  ExteriorAlgebra.lift K
    ⟨{ toFun := fun v ↦ DirectSum.lof K ℤ (fun p : ℤ ↦ ↥(degOneGrading K m p)) 1
          ⟨ExteriorAlgebra.ι K v, ι_mem_degOneGrading_one K m v⟩
       map_add' := fun u v ↦ by
         rw [← map_add]
         congr 1
         ext
         exact map_add (ExteriorAlgebra.ι K) u v
       map_smul' := fun c v ↦ by
         rw [RingHom.id_apply, ← map_smul]
         congr 1
         ext
         exact map_smul (ExteriorAlgebra.ι K) c v },
     fun v ↦ by
       simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.lof_eq_of, DirectSum.of_mul_of]
       rw [← map_zero (DirectSum.of (fun p : ℤ ↦ ↥(degOneGrading K m p)) (1 + 1))]
       congr 1
       ext
       change ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K v = 0
       exact ExteriorAlgebra.ι_sq_zero (R := K) v⟩

/-- Right-inverse property of `degOneGradingLiftι` on homogeneous elements. -/
theorem degOneGradingLiftι_eq (p : ℤ) (x : degOneGrading K m p) :
    degOneGradingLiftι K m x = DirectSum.of (fun q : ℤ ↦ ↥(degOneGrading K m q)) p x := by
  by_cases hp : 0 ≤ p
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
    rcases x with ⟨x, hx⟩
    rw [degOneGrading_natCast] at hx
    dsimp only [Subtype.coe_mk]
    clear hp
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap c =>
      simp_rw [AlgHom.commutes, DirectSum.algebraMap_apply]
      rfl
    | add u₁ u₂ k hu₁ hu₂ ihx ihy =>
      have hu₁' : u₁ ∈ degOneGrading K m (k : ℤ) := by rw [degOneGrading_natCast]; exact hu₁
      have hu₂' : u₂ ∈ degOneGrading K m (k : ℤ) := by rw [degOneGrading_natCast]; exact hu₂
      rw [map_add, ihx hu₁', ihy hu₂', ← map_add]
      rfl
    | mem_mul u hu k y' hy' ih =>
      obtain ⟨v, rfl⟩ := hu
      have hy'' : y' ∈ degOneGrading K m (k : ℤ) := by rw [degOneGrading_natCast]; exact hy'
      rw [map_mul, ih hy'']
      have hι : degOneGradingLiftι K m (ExteriorAlgebra.ι K v) =
          DirectSum.of (fun q : ℤ ↦ ↥(degOneGrading K m q)) 1
            ⟨ExteriorAlgebra.ι K v, ι_mem_degOneGrading_one K m v⟩ := by
        simp [degOneGradingLiftι, DirectSum.lof_eq_of]
      rw [hι, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq
        (Sigma.subtype_ext (add_comm 1 (k : ℤ)) rfl)
  · push Not at hp
    rcases x with ⟨x, hx⟩
    rw [degOneGrading_of_neg K m hp, Submodule.mem_bot] at hx
    subst hx
    change degOneGradingLiftι K m 0 = DirectSum.of (fun q : ℤ ↦ ↥(degOneGrading K m q)) p 0
    rw [map_zero, map_zero]

/-- Left-inverse property of `degOneGradingLiftι` on the exterior algebra. -/
theorem degOneGradingLiftι_leftInverse :
    (DirectSum.coeAlgHom (degOneGrading K m)).comp (degOneGradingLiftι K m) =
      AlgHom.id K (ExteriorAlgebra K (Fin m → K)) := by
  apply ExteriorAlgebra.hom_ext
  refine LinearMap.ext fun v ↦ ?_
  simp [degOneGradingLiftι, DirectSum.lof_eq_of]

/-- `GradedAlgebra` instance for `degOneGrading K m`. -/
noncomputable instance instGradedAlgebraDegOneGrading : GradedAlgebra (degOneGrading K m) :=
  GradedAlgebra.ofAlgHom (degOneGrading K m)
    (degOneGradingLiftι K m)
    (degOneGradingLiftι_leftInverse K m)
    (degOneGradingLiftι_eq K m)

private lemma negOnePow_add_one_mul (a b : ℤ) :
    ((a + 1) * b).negOnePow = (a * b).negOnePow * b.negOnePow := by
  have h : (a + 1) * b = a * b + b := by ring
  rw [h, Int.negOnePow_add]

/-- `IsGradedCommutative` instance for `degOneGrading K m` over any commutative ring `K`. -/
instance instIsGradedCommutativeDegOneGrading :
    TauCeti.IsGradedCommutative (degOneGrading K m) where
  mul_comm_koszul {i j a b} ha hb := by
    have hι_comm : ∀ (v : Fin m → K) (q : ℤ) (y : ExteriorAlgebra K (Fin m → K)),
        y ∈ degOneGrading K m q →
        ExteriorAlgebra.ι K v * y = (1 * q).negOnePow • (y * ExteriorAlgebra.ι K v) := by
      intro v q y hy
      by_cases hq : 0 ≤ q
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = q := ⟨q.toNat, Int.toNat_of_nonneg hq⟩
        rw [degOneGrading_natCast] at hy
        clear hq
        induction hy using Submodule.pow_induction_on_left' with
        | algebraMap c =>
          simp [Algebra.commutes]
        | add u₁ u₂ _ _ _ ih₁ ih₂ =>
          rw [mul_add, ih₁, ih₂, add_mul, smul_add]
        | mem_mul u hu k y' _ ih =>
          obtain ⟨w, rfl⟩ := hu
          have hvw : ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w =
              -(ExteriorAlgebra.ι K w * ExteriorAlgebra.ι K v) := by
            apply eq_neg_of_add_eq_zero_left
            have hsq := ExteriorAlgebra.ι_sq_zero (R := K) (v + w)
            rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
              ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
            exact hsq
          calc
            ExteriorAlgebra.ι K v * (ExteriorAlgebra.ι K w * y')
              = (ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w) * y' := by rw [mul_assoc]
            _ = -(ExteriorAlgebra.ι K w * (ExteriorAlgebra.ι K v * y')) := by
                rw [hvw, neg_mul, mul_assoc]
            _ = -(ExteriorAlgebra.ι K w * ((1 * (k : ℤ)).negOnePow •
                  (y' * ExteriorAlgebra.ι K v))) := by rw [ih]
            _ = ((1 * ((k + 1 : ℕ) : ℤ)).negOnePow) •
                  ((ExteriorAlgebra.ι K w * y') * ExteriorAlgebra.ι K v) := by
                rw [mul_smul_comm, mul_assoc, ← Units.neg_smul]
                congr 1
                push_cast
                rw [one_mul, one_mul, Int.negOnePow_add, Int.negOnePow_one]
                simp
      · push Not at hq
        rw [degOneGrading_of_neg K m hq, Submodule.mem_bot] at hy
        subst hy
        simp
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = i := ⟨i.toNat, Int.toNat_of_nonneg hi⟩
      rw [degOneGrading_natCast] at ha
      clear hi
      induction ha using Submodule.pow_induction_on_left' with
      | algebraMap c =>
        simp [Algebra.commutes]
      | add u₁ u₂ _ _ _ ih₁ ih₂ =>
        rw [add_mul, ih₁, ih₂, mul_add, smul_add]
      | mem_mul u hu k a' _ ih =>
        obtain ⟨v, rfl⟩ := hu
        calc
          (ExteriorAlgebra.ι K v * a') * b
            = ExteriorAlgebra.ι K v * (a' * b) := by rw [mul_assoc]
          _ = ExteriorAlgebra.ι K v * (((k : ℤ) * j).negOnePow • (b * a')) := by rw [ih]
          _ = ((k : ℤ) * j).negOnePow • ((ExteriorAlgebra.ι K v * b) * a') := by
              rw [mul_smul_comm, mul_assoc]
          _ = ((k : ℤ) * j).negOnePow •
                (((1 * j).negOnePow • (b * ExteriorAlgebra.ι K v)) * a') := by
              rw [hι_comm v j b hb]
          _ = (((k + 1 : ℕ) : ℤ) * j).negOnePow • (b * (ExteriorAlgebra.ι K v * a')) := by
              rw [smul_mul_assoc, smul_smul, mul_assoc]
              congr 1
              push_cast
              rw [one_mul, negOnePow_add_one_mul]
    · push Not at hi
      rw [degOneGrading_of_neg K m hi, Submodule.mem_bot] at ha
      subst ha
      simp

/-- The `i`-th standard degree-`1` generator of `ExteriorAlgebra K (Fin m → K)`. -/
noncomputable def extGen (i : Fin m) : ExteriorAlgebra K (Fin m → K) :=
  ExteriorAlgebra.ι K (Pi.single i (1 : K))

/-- Unfolding lemma for `extGen`. -/
theorem extGen_def (i : Fin m) :
    extGen K m i = ExteriorAlgebra.ι K (Pi.single i (1 : K)) :=
  rfl

/-- Each generator `extGen K m i` lies in degree `1`. -/
theorem extGen_mem_one (i : Fin m) : extGen K m i ∈ degOneGrading K m 1 :=
  ι_mem_degOneGrading_one K m (Pi.single i (1 : K))

/-- Squares of degree-`1` generators vanish: `extGen K m i * extGen K m i = 0`. -/
@[simp]
theorem extGen_mul_self (i : Fin m) : extGen K m i * extGen K m i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

/-- Degree-`1` generators anticommute:
`extGen K m i * extGen K m j = -(extGen K m j * extGen K m i)`. -/
theorem extGen_mul_swap (i j : Fin m) :
    extGen K m i * extGen K m j = -(extGen K m j * extGen K m i) := by
  apply eq_neg_of_add_eq_zero_left
  have hsq := ExteriorAlgebra.ι_sq_zero (R := K)
    ((Pi.single i (1 : K) : Fin m → K) + Pi.single j (1 : K))
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at hsq
  exact hsq

/-- The standard `K`-basis of `ExteriorAlgebra K (Fin m → K)` indexed by `Finset (Fin m)`. -/
noncomputable def stdExteriorBasis :
    Module.Basis (Finset (Fin m)) K (ExteriorAlgebra K (Fin m → K)) :=
  (Pi.basisFun K (Fin m)).ExteriorAlgebra

/-- Unfolding lemma for `stdExteriorBasis`. -/
theorem stdExteriorBasis_def :
    stdExteriorBasis K m = (Pi.basisFun K (Fin m)).ExteriorAlgebra :=
  rfl

/-- Every basis element `stdExteriorBasis K m s` has homogeneous degree `s.card`. -/
theorem stdExteriorBasis_mem_grading (s : Finset (Fin m)) :
    stdExteriorBasis K m s ∈ degOneGrading K m (s.card : ℤ) := by
  have h := ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun K (Fin m))
    (Set.powersetCard.ofCard (rfl : #s = #s))
  rw [degOneGrading_natCast, stdExteriorBasis]
  change (Pi.basisFun K (Fin m)).ExteriorAlgebra
    (Set.powersetCard.ofCard (rfl : #s = #s)).1 ∈ ⋀[K]^#s (Fin m → K)
  rw [h]
  exact SetLike.coe_mem _

/-- The empty-set basis element is `1`. -/
@[simp]
theorem stdExteriorBasis_empty :
    stdExteriorBasis K m ∅ = 1 := by
  have h := ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun K (Fin m))
    (Set.powersetCard.ofCard (Finset.card_empty : #(∅ : Finset (Fin m)) = 0))
  rw [stdExteriorBasis]
  change (Pi.basisFun K (Fin m)).ExteriorAlgebra
    (Set.powersetCard.ofCard (Finset.card_empty : #(∅ : Finset (Fin m)) = 0)).1 = 1
  rw [h, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  exact ExteriorAlgebra.ιMulti_zero_apply _

/-- A singleton basis element `{i}` equals `extGen K m i`. -/
@[simp]
theorem stdExteriorBasis_singleton (i : Fin m) :
    stdExteriorBasis K m {i} = extGen K m i := by
  let s1 : Set.powersetCard (Fin m) 1 :=
    Set.powersetCard.ofCard (Finset.card_singleton i)
  have h := ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun K (Fin m)) s1
  rw [stdExteriorBasis]
  change (Pi.basisFun K (Fin m)).ExteriorAlgebra s1.1 = extGen K m i
  rw [h, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  change ExteriorAlgebra.ιMulti K 1 _ = extGen K m i
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  let f := Set.powersetCard.ofFinEmbEquiv.symm s1
  have hs1_eq : Finset.map f.toEmbedding Finset.univ = s1.1 :=
    congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply s1)
  have h0 : f 0 = i := by
    have hmem : f 0 ∈ s1.1 := hs1_eq ▸ Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    exact Finset.mem_singleton.mp hmem
  simp [extGen, f, h0]

/-- Product of two disjoint singleton basis elements in ascending index order. -/
theorem extGen_mul_extGen_of_lt {i j : Fin m} (hij : i < j) :
    extGen K m i * extGen K m j = stdExteriorBasis K m {i, j} := by
  have hcard : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair (ne_of_lt hij)
  let s2 : Set.powersetCard (Fin m) 2 := Set.powersetCard.ofCard hcard
  have h := ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun K (Fin m)) s2
  rw [stdExteriorBasis]
  change extGen K m i * extGen K m j = (Pi.basisFun K (Fin m)).ExteriorAlgebra s2.1
  rw [h, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  change extGen K m i * extGen K m j = ExteriorAlgebra.ιMulti K 2 _
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  let f := Set.powersetCard.ofFinEmbEquiv.symm s2
  have hs2_eq : Finset.map f.toEmbedding Finset.univ = s2.1 :=
    congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply s2)
  have hmem0 : f 0 ∈ ({i, j} : Finset (Fin m)) := by
    change f 0 ∈ s2.1
    rw [← hs2_eq]
    exact Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩
  have hmem1 : f 1 ∈ ({i, j} : Finset (Fin m)) := by
    change f 1 ∈ s2.1
    rw [← hs2_eq]
    exact Finset.mem_map.mpr ⟨1, Finset.mem_univ 1, rfl⟩
  have hlt : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 2) < 1)
  have hf0 : f 0 = i := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
    · omega
    · exact h0
    · change (f 0).val < (f 1).val at hlt; omega
    · omega
  have hf1 : f 1 = j := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
    · omega
    · exact h1
    · change (f 0).val < (f 1).val at hlt; omega
    · omega
  simp [extGen, f, hf0, hf1, Matrix.vecTail]

/-- Multiplying two standard basis elements `stdExteriorBasis K m s` and `stdExteriorBasis K m t`
gives an integer scalar multiple (`0` or `±1`) of `stdExteriorBasis K m (s ∪ t)`. -/
theorem stdExteriorBasis_mul_exists_smul (s t : Finset (Fin m)) :
    ∃ ε : ℤ,
      stdExteriorBasis K m s * stdExteriorBasis K m t = ε • stdExteriorBasis K m (s ∪ t) := by
  let s' : Set.powersetCard (Fin m) #s := Set.powersetCard.ofCard rfl
  let t' : Set.powersetCard (Fin m) #t := Set.powersetCard.ofCard rfl
  by_cases hdisj : Disjoint s t
  · have hmul := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun K (Fin m)) s' t' hdisj
    refine ⟨(Set.powersetCard.permOfDisjoint (s := s') (t := t') hdisj).sign, ?_⟩
    change (Pi.basisFun K (Fin m)).ExteriorAlgebra s'.1 *
      (Pi.basisFun K (Fin m)).ExteriorAlgebra t'.1 = _
    rw [hmul, Units.smul_def]
    have hunion : (Set.powersetCard.disjUnion (s := s') (t := t') hdisj).1 = s ∪ t :=
      Finset.disjUnion_eq_union s t hdisj
    change ↑(Equiv.Perm.sign (Set.powersetCard.permOfDisjoint hdisj)) •
        (Pi.basisFun K (Fin m)).ExteriorAlgebra
          (Set.powersetCard.disjUnion (s := s') (t := t') hdisj).1 =
      ↑(Equiv.Perm.sign (Set.powersetCard.permOfDisjoint hdisj)) •
        (Pi.basisFun K (Fin m)).ExteriorAlgebra (s ∪ t)
    rw [hunion]
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    exact ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun K (Fin m)) s' t' hdisj

/-- The `K`-submodule of `ExteriorAlgebra K (Fin m → K)` spanned by `stdExteriorBasis K m s` over
finsets `s` satisfying `P s`. -/
noncomputable def upwardClosedBasisSpan (P : Finset (Fin m) → Prop) :
    Submodule K (ExteriorAlgebra K (Fin m → K)) :=
  Submodule.span K ((stdExteriorBasis K m) '' { s | P s })

/-- If `P` is upward-closed (`s ⊆ t → P s → P t`), then `upwardClosedBasisSpan K m P` is closed
under left multiplication by any element of `ExteriorAlgebra K (Fin m → K)`. -/
theorem mul_mem_upwardClosedBasisSpan_left {P : Finset (Fin m) → Prop}
    (hP : ∀ ⦃s t : Finset (Fin m)⦄, s ⊆ t → P s → P t)
    (a : ExteriorAlgebra K (Fin m → K)) {x : ExteriorAlgebra K (Fin m → K)}
    (hx : x ∈ upwardClosedBasisSpan K m P) :
    a * x ∈ upwardClosedBasisSpan K m P := by
  have hgen : ∀ (r : Fin m) {y : ExteriorAlgebra K (Fin m → K)},
      y ∈ upwardClosedBasisSpan K m P → extGen K m r * y ∈ upwardClosedBasisSpan K m P := by
    intro r y hy
    refine Submodule.span_induction
      (p := fun y _ ↦ extGen K m r * y ∈ upwardClosedBasisSpan K m P) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨s, hs, rfl⟩
      rw [← stdExteriorBasis_singleton K m r]
      obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul K m {r} s
      rw [hε]
      exact Submodule.smul_mem (upwardClosedBasisSpan K m P) ε
        (Submodule.subset_span
          (Set.mem_image_of_mem (stdExteriorBasis K m) (hP Finset.subset_union_right hs)))
    · rw [mul_zero]; exact zero_mem _
    · intro u v _ _ hu hv; rw [mul_add]; exact add_mem hu hv
    · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  induction a using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ c hx
  | add u v ihu ihv =>
    rw [add_mul]
    exact add_mem ihu ihv
  | ι_mul b v ihb =>
    have hv : ExteriorAlgebra.ι K v = ∑ r : Fin m, v r • extGen K m r := by
      simp only [extGen, ← map_smul, ← map_sum]
      congr 1; ext j; simp [Pi.single_apply]
    change (ExteriorAlgebra.ι K v * b) * x ∈ upwardClosedBasisSpan K m P
    rw [mul_assoc, hv, Finset.sum_mul]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ (v r) (hgen r ihb)

/-- If `P` is upward-closed (`s ⊆ t → P s → P t`), then `upwardClosedBasisSpan K m P` is closed
under right multiplication by any element of `ExteriorAlgebra K (Fin m → K)`. -/
theorem mul_mem_upwardClosedBasisSpan_right {P : Finset (Fin m) → Prop}
    (hP : ∀ ⦃s t : Finset (Fin m)⦄, s ⊆ t → P s → P t)
    {x : ExteriorAlgebra K (Fin m → K)} (hx : x ∈ upwardClosedBasisSpan K m P)
    (b : ExteriorAlgebra K (Fin m → K)) :
    x * b ∈ upwardClosedBasisSpan K m P := by
  have hgen : ∀ (r : Fin m) {y : ExteriorAlgebra K (Fin m → K)},
      y ∈ upwardClosedBasisSpan K m P → y * extGen K m r ∈ upwardClosedBasisSpan K m P := by
    intro r y hy
    refine Submodule.span_induction
      (p := fun y _ ↦ y * extGen K m r ∈ upwardClosedBasisSpan K m P) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨s, hs, rfl⟩
      rw [← stdExteriorBasis_singleton K m r]
      obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul K m s {r}
      rw [hε]
      exact Submodule.smul_mem (upwardClosedBasisSpan K m P) ε
        (Submodule.subset_span
          (Set.mem_image_of_mem (stdExteriorBasis K m) (hP Finset.subset_union_left hs)))
    · rw [zero_mul]; exact zero_mem _
    · intro u v _ _ hu hv; rw [add_mul]; exact add_mem hu hv
    · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
  induction b using CliffordAlgebra.right_induction with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact Submodule.smul_mem _ c hx
  | add u v ihu ihv =>
    rw [mul_add]
    exact add_mem ihu ihv
  | mul_ι v a iha =>
    have hv : ExteriorAlgebra.ι K v = ∑ r : Fin m, v r • extGen K m r := by
      simp only [extGen, ← map_smul, ← map_sum]
      congr 1; ext j; simp [Pi.single_apply]
    change x * (a * ExteriorAlgebra.ι K v) ∈ upwardClosedBasisSpan K m P
    rw [← mul_assoc, hv, Finset.mul_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ (v r) (hgen r iha)

/-- Any element in `upwardClosedBasisSpan K m P` has zero coordinate along `s` whenever `¬ P s`. -/
theorem coord_eq_zero_of_mem_upwardClosedBasisSpan {P : Finset (Fin m) → Prop}
    {s : Finset (Fin m)} (hs : ¬ P s) {x : ExteriorAlgebra K (Fin m → K)}
    (hx : x ∈ upwardClosedBasisSpan K m P) :
    (stdExteriorBasis K m).coord s x = 0 := by
  refine Submodule.span_induction
    (p := fun y _ ↦ (stdExteriorBasis K m).coord s y = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨t, ht, rfl⟩
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff]
    intro hts
    exact absurd (hts ▸ ht) hs
  · simp
  · intro u v _ _ hu hv
    rw [map_add, hu, hv, add_zero]
  · intro c u _ hu
    rw [map_smul, hu, smul_zero]

/-! ### Twisted-derivation differential constructor on `ExteriorAlgebra K (Fin m → K)` -/

/-- The twisted-derivation algebra `E × E` on `E = ExteriorAlgebra K (Fin m → K)`, where
`(a, a') * (b, b') = (a * b, a' * b + CliffordAlgebra.involute a * b')`. -/
@[ext]
structure TwistedExtPair where
  /-- Underlying algebra element. -/
  fst : ExteriorAlgebra K (Fin m → K)
  /-- Derivation component. -/
  snd : ExteriorAlgebra K (Fin m → K)

instance : Zero (TwistedExtPair K m) := ⟨⟨0, 0⟩⟩
instance : One (TwistedExtPair K m) := ⟨⟨1, 0⟩⟩
instance : Add (TwistedExtPair K m) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (TwistedExtPair K m) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance : Sub (TwistedExtPair K m) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : SMul ℕ (TwistedExtPair K m) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
instance : SMul ℤ (TwistedExtPair K m) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
instance : SMul K (TwistedExtPair K m) := ⟨fun c x ↦ ⟨c • x.fst, c • x.snd⟩⟩
instance : Mul (TwistedExtPair K m) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.snd * y.fst + CliffordAlgebra.involute x.fst * y.snd⟩⟩

@[simp] private lemma fst_zero : (0 : TwistedExtPair K m).fst = 0 := rfl
@[simp] private lemma snd_zero : (0 : TwistedExtPair K m).snd = 0 := rfl
@[simp] private lemma fst_one : (1 : TwistedExtPair K m).fst = 1 := rfl
@[simp] private lemma snd_one : (1 : TwistedExtPair K m).snd = 0 := rfl
@[simp] private lemma fst_add (x y : TwistedExtPair K m) : (x + y).fst = x.fst + y.fst := rfl
@[simp] private lemma snd_add (x y : TwistedExtPair K m) : (x + y).snd = x.snd + y.snd := rfl
@[simp] private lemma fst_neg (x : TwistedExtPair K m) : (-x).fst = -x.fst := rfl
@[simp] private lemma snd_neg (x : TwistedExtPair K m) : (-x).snd = -x.snd := rfl
@[simp] private lemma fst_sub (x y : TwistedExtPair K m) : (x - y).fst = x.fst - y.fst := rfl
@[simp] private lemma snd_sub (x y : TwistedExtPair K m) : (x - y).snd = x.snd - y.snd := rfl
@[simp] private lemma fst_nsmul (n : ℕ) (x : TwistedExtPair K m) : (n • x).fst = n • x.fst := rfl
@[simp] private lemma snd_nsmul (n : ℕ) (x : TwistedExtPair K m) : (n • x).snd = n • x.snd := rfl
@[simp] private lemma fst_zsmul (n : ℤ) (x : TwistedExtPair K m) : (n • x).fst = n • x.fst := rfl
@[simp] private lemma snd_zsmul (n : ℤ) (x : TwistedExtPair K m) : (n • x).snd = n • x.snd := rfl
@[simp] private lemma fst_smul (c : K) (x : TwistedExtPair K m) : (c • x).fst = c • x.fst := rfl
@[simp] private lemma snd_smul (c : K) (x : TwistedExtPair K m) : (c • x).snd = c • x.snd := rfl
@[simp] private lemma fst_mul (x y : TwistedExtPair K m) : (x * y).fst = x.fst * y.fst := rfl
@[simp] private lemma snd_mul (x y : TwistedExtPair K m) :
    (x * y).snd = x.snd * y.fst + CliffordAlgebra.involute x.fst * y.snd := rfl

instance : Ring (TwistedExtPair K m) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n a := n • a
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [add_mul]
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul n a := n • a
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp [add_mul]
  zsmul_neg' n a := by
    ext <;> simp only [fst_zsmul, snd_zsmul, fst_neg, snd_neg, negSucc_zsmul, natCast_zsmul]
  left_distrib a b c := by
    ext <;> simp only [fst_mul, snd_mul, fst_add, snd_add, mul_add]
    abel
  right_distrib a b c := by
    ext <;> simp only [fst_mul, snd_mul, fst_add, snd_add, add_mul, map_add]
    abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by
    ext <;> simp only [fst_mul, snd_mul, mul_add, add_mul, mul_assoc, map_mul]
    abel
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp

instance : Algebra K (TwistedExtPair K m) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap K _ c, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun c₁ c₂ ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun c₁ c₂ ↦ by ext <;> simp }
  commutes' c x := by
    ext
    · exact Algebra.commutes c x.fst
    · simp [Algebra.commutes]
  smul_def' c x := by
    ext
    · exact Algebra.smul_def c x.fst
    · simp [Algebra.smul_def]

private lemma involute_eq_negOnePow_of_mem {p : ℤ} {a : ExteriorAlgebra K (Fin m → K)}
    (ha : a ∈ degOneGrading K m p) :
    CliffordAlgebra.involute (Q := (0 : QuadraticForm K (Fin m → K))) a = p.negOnePow • a := by
  by_cases hp : 0 ≤ p
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
    rw [degOneGrading_natCast] at ha
    clear hp
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap c =>
      simp
    | add u₁ u₂ _ _ _ ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂, smul_add]
    | mem_mul u hu k a' _ ih =>
      obtain ⟨v, rfl⟩ := hu
      rw [map_mul, CliffordAlgebra.involute_ι, ih, neg_mul, mul_smul_comm, ← Units.neg_smul]
      congr 1
      push_cast
      rw [Int.negOnePow_add, Int.negOnePow_one]
      simp
  · push Not at hp
    rw [degOneGrading_of_neg K m hp, Submodule.mem_bot] at ha
    subst ha
    simp

/-- Universal algebra lift `ExteriorAlgebra K (Fin m → K) →ₐ[K] TwistedExtPair K m` encoding a
twisted derivation on generators. -/
noncomputable def degOneExteriorLift (dGen : Fin m → ExteriorAlgebra K (Fin m → K))
    (hdeg : ∀ i, dGen i ∈ degOneGrading K m 2) :
    ExteriorAlgebra K (Fin m → K) →ₐ[K] TwistedExtPair K m :=
  ExteriorAlgebra.lift K
    ⟨{ toFun := fun v ↦ ⟨ExteriorAlgebra.ι K v, ∑ i : Fin m, v i • dGen i⟩
       map_add' := fun v w ↦ by
         ext
         · exact map_add _ _ _
         · simp [add_smul, Finset.sum_add_distrib]
       map_smul' := fun c v ↦ by
         ext
         · exact map_smul _ _ _
         · simp [mul_smul, Finset.smul_sum] },
     fun v ↦ by
       ext
       · exact ExteriorAlgebra.ι_sq_zero v
       · change (∑ i : Fin m, v i • dGen i) * ExteriorAlgebra.ι K v +
           CliffordAlgebra.involute (ExteriorAlgebra.ι K v) * (∑ i : Fin m, v i • dGen i) = 0
         rw [CliffordAlgebra.involute_ι, neg_mul]
         have hcomm : (∑ i : Fin m, v i • dGen i) * ExteriorAlgebra.ι K v =
             ExteriorAlgebra.ι K v * (∑ i : Fin m, v i • dGen i) := by
           rw [Finset.sum_mul, Finset.mul_sum]
           refine Finset.sum_congr rfl fun i _ ↦ ?_
           rw [smul_mul_assoc, mul_smul_comm]
           congr 1
           have h2 : dGen i ∈ degOneGrading K m 2 := hdeg i
           have h1 : ExteriorAlgebra.ι K v ∈ degOneGrading K m 1 :=
             ι_mem_degOneGrading_one K m v
           have hkc := (instIsGradedCommutativeDegOneGrading K m).mul_comm_koszul h2 h1
           rw [show (2 * 1 : ℤ).negOnePow = 1 by decide, one_smul] at hkc
           exact hkc
         rw [hcomm, add_neg_cancel]⟩

private lemma degOneExteriorLift_fst (dGen : Fin m → ExteriorAlgebra K (Fin m → K))
    (hdeg : ∀ i, dGen i ∈ degOneGrading K m 2) (a : ExteriorAlgebra K (Fin m → K)) :
    (degOneExteriorLift K m dGen hdeg a).fst = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes]
    rfl
  | ι v =>
    rw [degOneExteriorLift, ExteriorAlgebra.lift_ι_apply]
    rfl
  | add x y hx hy =>
    rw [map_add]
    exact congrArg₂ (· + ·) hx hy
  | mul x y hx hy =>
    rw [map_mul]
    exact congrArg₂ (· * ·) hx hy

/-- Universal `K`-linear graded derivation of degree `+1` on `ExteriorAlgebra K (Fin m → K)`
determined by `d (extGen K m i) = dGen i ∈ degOneGrading K m 2`. -/
noncomputable def degOneExteriorDiff (dGen : Fin m → ExteriorAlgebra K (Fin m → K))
    (hdeg : ∀ i, dGen i ∈ degOneGrading K m 2) :
    ExteriorAlgebra K (Fin m → K) →ₗ[K] ExteriorAlgebra K (Fin m → K) where
  toFun a := (degOneExteriorLift K m dGen hdeg a).snd
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

/-- Unfolding lemma for `degOneExteriorDiff` on an element `a`. -/
theorem degOneExteriorDiff_apply (dGen : Fin m → ExteriorAlgebra K (Fin m → K))
    (hdeg : ∀ i, dGen i ∈ degOneGrading K m 2) (a : ExteriorAlgebra K (Fin m → K)) :
    degOneExteriorDiff K m dGen hdeg a = (degOneExteriorLift K m dGen hdeg a).snd :=
  rfl

/-- `degOneExteriorDiff` vanishes on scalar multiples `algebraMap K _ c`. -/
@[simp]
theorem degOneExteriorDiff_algebraMap (dGen : Fin m → ExteriorAlgebra K (Fin m → K))
    (hdeg : ∀ i, dGen i ∈ degOneGrading K m 2) (c : K) :
    degOneExteriorDiff K m dGen hdeg (algebraMap K _ c) = 0 := by
  rw [degOneExteriorDiff_apply, AlgHom.commutes]
  rfl

private lemma degOneExteriorDiff_ι (dGen : Fin m → ExteriorAlgebra K (Fin m → K))
    (hdeg : ∀ i, dGen i ∈ degOneGrading K m 2) (v : Fin m → K) :
    degOneExteriorDiff K m dGen hdeg (ExteriorAlgebra.ι K v) = ∑ i : Fin m, v i • dGen i := by
  change (degOneExteriorLift K m dGen hdeg (ExteriorAlgebra.ι K v)).snd = _
  rw [degOneExteriorLift, ExteriorAlgebra.lift_ι_apply]
  rfl

/-- Value of `degOneExteriorDiff` on the `i`-th generator `extGen K m i`. -/
@[simp]
theorem degOneExteriorDiff_extGen (dGen : Fin m → ExteriorAlgebra K (Fin m → K))
    (hdeg : ∀ i, dGen i ∈ degOneGrading K m 2) (i : Fin m) :
    degOneExteriorDiff K m dGen hdeg (extGen K m i) = dGen i := by
  rw [extGen, degOneExteriorDiff_ι]
  simp [Pi.single_apply]

/-- `degOneExteriorDiff` satisfies the Koszul graded Leibniz rule on homogeneous elements. -/
theorem degOneExteriorDiff_leibniz (dGen : Fin m → ExteriorAlgebra K (Fin m → K))
    (hdeg : ∀ i, dGen i ∈ degOneGrading K m 2) {p : ℤ} {a : ExteriorAlgebra K (Fin m → K)}
    (ha : a ∈ degOneGrading K m p) (b : ExteriorAlgebra K (Fin m → K)) :
    degOneExteriorDiff K m dGen hdeg (a * b) =
      degOneExteriorDiff K m dGen hdeg a * b +
        p.negOnePow • (a * degOneExteriorDiff K m dGen hdeg b) := by
  have hmul : degOneExteriorDiff K m dGen hdeg (a * b) =
      degOneExteriorDiff K m dGen hdeg a * b +
        CliffordAlgebra.involute (Q := (0 : QuadraticForm K (Fin m → K))) a *
          degOneExteriorDiff K m dGen hdeg b := by
    dsimp [degOneExteriorDiff]
    rw [map_mul, snd_mul, degOneExteriorLift_fst, degOneExteriorLift_fst]
  rw [hmul, involute_eq_negOnePow_of_mem K m ha, smul_mul_assoc]

/-- `degOneExteriorDiff` raises homogeneous degree by `1`. -/
theorem degOneExteriorDiff_map_mem (dGen : Fin m → ExteriorAlgebra K (Fin m → K))
    (hdeg : ∀ i, dGen i ∈ degOneGrading K m 2) {p : ℤ} {a : ExteriorAlgebra K (Fin m → K)}
    (ha : a ∈ degOneGrading K m p) :
    degOneExteriorDiff K m dGen hdeg a ∈ degOneGrading K m (p + 1) := by
  by_cases hp : 0 ≤ p
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
    rw [degOneGrading_natCast] at ha
    clear hp
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap c =>
      have h0 : degOneExteriorDiff K m dGen hdeg (algebraMap K _ c) = 0 := by
        dsimp [degOneExteriorDiff]
        rw [AlgHom.commutes]
        rfl
      rw [h0]
      exact zero_mem _
    | add u₁ u₂ _ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact add_mem ih₁ ih₂
    | mem_mul u hu k y hy ih =>
      obtain ⟨v, rfl⟩ := hu
      have hx1 : ExteriorAlgebra.ι K v ∈ degOneGrading K m 1 := ι_mem_degOneGrading_one K m v
      have hyk : y ∈ degOneGrading K m (k : ℤ) := by
        rw [degOneGrading_natCast]
        exact hy
      rw [degOneExteriorDiff_leibniz K m dGen hdeg hx1 y]
      refine add_mem ?_ ?_
      · have hd1 : degOneExteriorDiff K m dGen hdeg (ExteriorAlgebra.ι K v) ∈
            degOneGrading K m 2 := by
          rw [degOneExteriorDiff_ι]
          exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hdeg i)
        have hmul := degOneGrading_mul_mem K m hd1 hyk
        convert hmul using 2
        push_cast
        ring
      · refine Submodule.smul_mem _ _ ?_
        have hmul := degOneGrading_mul_mem K m hx1 ih
        convert hmul using 2
        push_cast
        ring
  · push Not at hp
    rw [degOneGrading_of_neg K m hp, Submodule.mem_bot] at ha
    subst ha
    simp

/-- If `d (dGen i) = 0` for every generator `i : Fin m`, then `degOneExteriorDiff` squares to zero
and defines a commutative differential graded `K`-algebra (`TauCeti.IsCommDGAlgebra`). -/
theorem isCommDGAlgebra_degOneExterior (dGen : Fin m → ExteriorAlgebra K (Fin m → K))
    (hdeg : ∀ i, dGen i ∈ degOneGrading K m 2)
    (hsq : ∀ i, degOneExteriorDiff K m dGen hdeg (dGen i) = 0) :
    TauCeti.IsCommDGAlgebra (degOneGrading K m) (degOneExteriorDiff K m dGen hdeg) :=
  ⟨{ map_mem := degOneExteriorDiff_map_mem K m dGen hdeg
     leibniz := degOneExteriorDiff_leibniz K m dGen hdeg
     sq_zero := fun a ↦ by
       induction a using CliffordAlgebra.left_induction with
       | algebraMap c =>
         have h0 : degOneExteriorDiff K m dGen hdeg (algebraMap K _ c) = 0 := by
           dsimp [degOneExteriorDiff]
           rw [AlgHom.commutes]
           rfl
         rw [h0, map_zero]
       | add x y ihx ihy =>
         rw [map_add, map_add, ihx, ihy, add_zero]
       | ι_mul y v hy =>
         have hv1 : ExteriorAlgebra.ι K v ∈ degOneGrading K m 1 := ι_mem_degOneGrading_one K m v
         have hdv2 : degOneExteriorDiff K m dGen hdeg
             (degOneExteriorDiff K m dGen hdeg (ExteriorAlgebra.ι K v)) = 0 := by
           have hv : ExteriorAlgebra.ι K v = ∑ i : Fin m, v i • extGen K m i := by
             simp only [extGen, ← map_smul, ← map_sum]
             congr 1; ext j; simp [Pi.single_apply]
           rw [hv, map_sum, map_sum]
           refine Finset.sum_eq_zero fun i _ ↦ ?_
           rw [map_smul, degOneExteriorDiff_extGen, map_smul, hsq i, smul_zero]
         have hdu_mem : degOneExteriorDiff K m dGen hdeg (ExteriorAlgebra.ι K v) ∈
             degOneGrading K m 2 :=
           degOneExteriorDiff_map_mem K m dGen hdeg hv1
         change degOneExteriorDiff K m dGen hdeg
           (degOneExteriorDiff K m dGen hdeg (ExteriorAlgebra.ι K v * y)) = 0
         rw [degOneExteriorDiff_leibniz K m dGen hdeg hv1 y, map_add,
           degOneExteriorDiff_leibniz K m dGen hdeg hdu_mem y,
           Int.negOnePow_one, Units.neg_smul, one_smul, map_neg,
           degOneExteriorDiff_leibniz K m dGen hdeg hv1 _,
           hdv2, hy, zero_mul, mul_zero, smul_zero, add_zero, zero_add,
           show (2 : ℤ).negOnePow = 1 by decide, one_smul, add_neg_cancel] },
   instIsGradedCommutativeDegOneGrading K m⟩

end DegOneExterior

end Papers.arxiv_2304_10296
