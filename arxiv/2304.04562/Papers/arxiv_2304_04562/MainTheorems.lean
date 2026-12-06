module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Balestrieri, "Degrees of closed
   points on hypersurfaces", arXiv:2304.04562v2, https://arxiv.org/abs/2304.04562v2, DOI:
   https://doi.org/10.1002/mana.202300160. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.QuadraticForm.Springer.OddDegree
public import PaperLib.FieldTheory.Separable.PrimeDegree
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2304_04562.Forms
public import Papers.arxiv_2304_04562.Partitions
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Main Degree-Reduction Theorems for Forms

Formalization of the main degree-reduction theorems in Section 3 (`\label{main}`, `\label{32}`,
`\label{34}`, `\label{mainprime}`) and Remark 1.4 (`L382-383`, `L422-423`) of Francesca Balestrieri,
*Degrees of closed points on hypersurfaces* (`arXiv:2304.04562`), under standard Lean axioms.

## Main declarations

- `IsSimpleExtension`, `isSimpleExtension_of_finrank_prime`,
  `finrank_tower_two_of_finrank_four_not_isSimpleExtension`: simple field extensions and the
  quadratic tower decomposition of non-simple quartic extensions.
- `exists_adjoinRoot_of_anisotropic_of_witness`,
  `exists_isotropic_extension_of_simple_of_badPartitions_eq_empty`: Theorem 3.6 (`\label{main}`),
  giving both the explicit quotient-field construction `AdjoinRoot p` from an explicit `K`-solution
  and the existence of an extension `L / k` with `[L : k] ∈ candidateDegrees d n` and `φ_L`
  isotropic.
- `cubic_isotropic_of_quadratic`: Corollary 3.7 (`\label{32}`), showing a cubic form isotropic
  over a quadratic extension is already isotropic over `k`.
- `cubic_isotropic_deg_one_or_five_of_simple_quartic`,
  `cubic_isotropic_of_non_simple_quartic`: Theorem 3.8 (`\label{34}`) and the non-simple quartic
  reduction.
- `exists_isotropic_extension_of_prime_degrees`: Corollary 3.10 (`\label{mainprime}`), covering
  distinct prime degree `d` and extension degree `n`.
- `isIsotropicOver_iff_of_odd_finrank_degree_two`,
  `exists_isotropic_extension_of_distinct_primes_symmetric`: Remark 1.4 (`L382-383`, `L422-423`),
  combining characteristic-free Springer theory for `d = 2` with Corollary 3.10.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04562
open TensorProduct
open scoped IntermediateField
section FieldTowers

/-- A field extension `K / k` is simple if `K = k(α)` for some primitive element `α : K`. -/
def IsSimpleExtension (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ α : K, IntermediateField.adjoin k {α} = ⊤

theorem isSimpleExtension_def (k K : Type*) [Field k] [Field K] [Algebra k K] :
    IsSimpleExtension k K = ∃ α : K, IntermediateField.adjoin k {α} = ⊤ := by
  rfl

@[simp]
theorem isSimpleExtension_iff (k K : Type*) [Field k] [Field K] [Algebra k K] :
    IsSimpleExtension k K ↔ ∃ α : K, IntermediateField.adjoin k {α} = ⊤ := by
  rfl

/-- Every field extension of prime degree is automatically simple. -/
theorem isSimpleExtension_of_finrank_prime {k K : Type*} [Field k] [Field K] [Algebra k K]
    (hp : (Module.finrank k K).Prime) : IsSimpleExtension k K := by
  have hgt : 1 < Module.finrank k K := hp.one_lt
  have hbot_lt : (⊥ : IntermediateField k K) < ⊤ := by
    refine bot_lt_iff_ne_bot.mpr ?_
    intro htop
    have h1 : Module.finrank k (⊤ : IntermediateField k K) = 1 := by
      rw [htop, IntermediateField.finrank_bot]
    rw [IntermediateField.finrank_top'] at h1
    omega
  obtain ⟨α, -, hα_not_bot⟩ := IsConcreteLE.exists_of_lt hbot_lt
  have : Module.Finite k K := Module.finite_of_finrank_pos hp.pos
  have hmul : Module.finrank k k⟮α⟯ * Module.finrank k⟮α⟯ K = Module.finrank k K :=
    Module.finrank_mul_finrank k k⟮α⟯ K
  have hne1 : Module.finrank k k⟮α⟯ ≠ 1 := by
    intro h1
    have : FiniteDimensional k k⟮α⟯ := Module.finite_of_finrank_pos (by omega)
    have hbot : k⟮α⟯ = ⊥ :=
      (IntermediateField.eq_of_le_of_finrank_eq bot_le
        (by rw [h1, IntermediateField.finrank_bot])).symm
    exact hα_not_bot (hbot ▸ IntermediateField.mem_adjoin_simple_self k α)
  have hdvd : Module.finrank k k⟮α⟯ ∣ Module.finrank k K := ⟨Module.finrank k⟮α⟯ K, hmul.symm⟩
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | htop
  · exact absurd h1 hne1
  · refine ⟨α, IntermediateField.eq_of_le_of_finrank_eq le_top ?_⟩
    rw [IntermediateField.finrank_top', htop]

/-- Any non-simple field extension `K / k` of degree `4` factors as a quadratic tower
`K / k(α) / k` with `[k(α) : k] = [K : k(α)] = 2`. -/
theorem finrank_tower_two_of_finrank_four_not_isSimpleExtension {k K : Type*} [Field k] [Field K]
    [Algebra k K] (h4 : Module.finrank k K = 4) (hns : ¬ IsSimpleExtension k K) :
    ∃ α : K, Module.finrank k k⟮α⟯ = 2 ∧ Module.finrank k⟮α⟯ K = 2 := by
  have hbot_lt : (⊥ : IntermediateField k K) < ⊤ := by
    refine bot_lt_iff_ne_bot.mpr ?_
    intro htop
    have h1 : Module.finrank k (⊤ : IntermediateField k K) = 1 := by
      rw [htop, IntermediateField.finrank_bot]
    rw [IntermediateField.finrank_top'] at h1
    omega
  obtain ⟨α, -, hα_not_bot⟩ := IsConcreteLE.exists_of_lt hbot_lt
  have hmul : Module.finrank k k⟮α⟯ * Module.finrank k⟮α⟯ K = 4 := by
    rw [Module.finrank_mul_finrank k k⟮α⟯ K, h4]
  have hne1 : Module.finrank k k⟮α⟯ ≠ 1 := by
    intro h1
    have : FiniteDimensional k k⟮α⟯ := Module.finite_of_finrank_pos (by omega)
    have hbot : k⟮α⟯ = ⊥ :=
      (IntermediateField.eq_of_le_of_finrank_eq bot_le
        (by rw [h1, IntermediateField.finrank_bot])).symm
    exact hα_not_bot (hbot ▸ IntermediateField.mem_adjoin_simple_self k α)
  have hne4 : Module.finrank k k⟮α⟯ ≠ 4 := by
    intro h4'
    have hr1 : Module.finrank k⟮α⟯ K = 1 := by
      rw [h4'] at hmul
      omega
    have htop : k⟮α⟯ = ⊤ := by
      have : Module.Finite k K := Module.finite_of_finrank_pos (by omega)
      have hfin1 : Module.finrank k k⟮α⟯ = Module.finrank k (⊤ : IntermediateField k K) := by
        rw [IntermediateField.finrank_top', h4, h4']
      exact IntermediateField.eq_of_le_of_finrank_eq le_top hfin1
    exact hns ⟨α, htop⟩
  have hdiv : Module.finrank k k⟮α⟯ ∣ 4 := ⟨Module.finrank k⟮α⟯ K, hmul.symm⟩
  have hpos : 0 < Module.finrank k k⟮α⟯ := by
    rcases Nat.eq_zero_or_pos (Module.finrank k k⟮α⟯) with h0 | hp
    · rw [h0, zero_mul] at hmul
      omega
    · exact hp
  have hle : Module.finrank k k⟮α⟯ ≤ 4 := Nat.le_of_dvd (by decide) hdiv
  have heq2 : Module.finrank k k⟮α⟯ = 2 := by
    have : Module.finrank k k⟮α⟯ = 1 ∨ Module.finrank k k⟮α⟯ = 2 ∨
        Module.finrank k k⟮α⟯ = 3 ∨ Module.finrank k k⟮α⟯ = 4 := by omega
    rcases this with h | h | h | h
    · exact absurd h hne1
    · exact h
    · rw [h] at hdiv
      norm_num at hdiv
    · exact absurd h hne4
  refine ⟨α, heq2, ?_⟩
  rw [heq2] at hmul
  omega

/-- Over a degree-`1` extension `L / k`, isotropy of `φ` over `L` is equivalent to isotropy of
`φ`. -/
theorem isIsotropicOver_iff_of_finrank_one {k : Type*} [Field k] {V : Type*} [AddCommGroup V]
    [Module k V] {L : Type*} [Field L] [Algebra k L] (h1 : Module.finrank k L = 1)
    (φ : V →ₚₗ[k] k) : IsIsotropicOver L φ ↔ IsIsotropic φ := by
  let e : k ≃ₐ[k] L :=
    AlgEquiv.ofBijective (Algebra.ofId k L) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1)
  constructor
  · intro h
    exact (isIsotropicOver_self_iff φ).mp (IsIsotropicOver.of_algHom e.symm.toAlgHom h)
  · intro h
    exact IsIsotropicOver.of_algHom e.toAlgHom ((isIsotropicOver_self_iff φ).mpr h)

end FieldTowers

section MainTheorem

universe u

private theorem exists_reduced_polyVec_of_adjoinRoot_isotropic {k : Type u} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] {f : Polynomial k} (hf_monic : f.Monic) (hf_deg : 0 < f.natDegree)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) {φ : V →ₚₗ[k] k}
    (u : AdjoinRoot f ⊗[k] V) (hu0 : u ≠ 0) (huev : evalScalar (AdjoinRoot f) φ u = 0) :
    ∃ s : Polynomial k ⊗[k] V,
      s ≠ 0 ∧ polyVecNatDegree b s < f.natDegree ∧ f ∣ evalScalar (Polynomial k) φ s := by
  classical
  let sCoord : ι → Polynomial k := fun i ↦
    AdjoinRoot.modByMonicHom hf_monic (b.coordBaseChange (AdjoinRoot f) i u)
  let s : Polynomial k ⊗[k] V := ∑ i : ι, sCoord i ⊗ₜ[k] b i
  have hs_mk : ∀ i : ι, AdjoinRoot.mk f (sCoord i) = b.coordBaseChange (AdjoinRoot f) i u :=
    fun i ↦ AdjoinRoot.mk_leftInverse hf_monic _
  have hs_map : (AdjoinRoot.mkₐ f).toLinearMap.rTensor V s = u := by
    rw [← b.sum_coordBaseChange_tmul_eq u]
    dsimp only [s]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    change AdjoinRoot.mk f (sCoord i) ⊗ₜ[k] b i = _
    rw [hs_mk i]
  have hs_ne : s ≠ 0 := by
    intro hs0
    apply hu0
    rw [← hs_map, hs0, map_zero]
  have hs_deg : ∀ i : ι, (b.coordBaseChange (Polynomial k) i s).natDegree < f.natDegree := by
    intro i
    have hci : b.coordBaseChange (Polynomial k) i s = sCoord i := by
      dsimp only [s]
      exact b.coordBaseChange_sum_tmul (Polynomial k) sCoord i
    rw [hci]
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (b.coordBaseChange (AdjoinRoot f) i u)
    have hmod : sCoord i = p %ₘ f := by
      dsimp only [sCoord]
      rw [← hp, AdjoinRoot.modByMonicHom_mk hf_monic p]
    rw [hmod]
    by_cases hp0 : p %ₘ f = 0
    · rw [hp0, Polynomial.natDegree_zero]
      exact hf_deg
    · have hlt := Polynomial.degree_modByMonic_lt p hf_monic
      exact (Polynomial.natDegree_lt_natDegree_iff hp0).mpr hlt
  have hpoly_deg : polyVecNatDegree b s < f.natDegree := by
    rw [polyVecNatDegree_def]
    by_cases hι : Nonempty ι
    · rw [Finset.sup_lt_iff hf_deg]
      intro i _
      exact hs_deg i
    · have : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hι)
      rw [this, Finset.sup_empty]
      exact hf_deg
  have hdvd : f ∣ evalScalar (Polynomial k) φ s := by
    rw [← AdjoinRoot.mk_eq_zero]
    change AdjoinRoot.mkₐ f (evalScalar (Polynomial k) φ s) = 0
    rw [← evalScalar_rTensor (AdjoinRoot.mkₐ f) φ s, hs_map, huev]
  exact ⟨s, hs_ne, hpoly_deg, hdvd⟩

private lemma sum_count_mul_eq_map_sum {α : Type*} [DecidableEq α] (F : Multiset α) (f : α → ℕ) :
    ∑ q ∈ F.toFinset, F.count q * f q = (F.map f).sum := by
  have hs := Multiset.toFinset_sum_count_nsmul_eq F
  have hsum : ∀ (S : Finset α) (g : α → Multiset α),
      ((∑ q ∈ S, g q).map f).sum = ∑ q ∈ S, ((g q).map f).sum := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]
  calc
    ∑ q ∈ F.toFinset, F.count q * f q =
        ∑ q ∈ F.toFinset, ((F.count q • ({q} : Multiset α)).map f).sum := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton,
        smul_eq_mul]
    _ = ((∑ q ∈ F.toFinset, F.count q • ({q} : Multiset α)).map f).sum :=
      (hsum F.toFinset _).symm
    _ = (F.map f).sum := by rw [hs]

/-- Explicit quotient-field version of Theorem 3.6 (`\label{main}`): given an anisotropic
degree-`d ≥ 2` form `φ`, a primitive element `α` of `K / k` of degree `n ≥ 2` coprime to `d`, an
explicit isotropic witness `w : K ⊗[k] V`, and `badPartitions d n (n * d - n - d) = ∅`, the
reduced polynomial `g = evalScalar k[X] φ s /ₘ minpoly k α` admits a monic irreducible factor `p`
with `p.natDegree ∈ candidateDegrees d n` such that `φ` is isotropic over `AdjoinRoot p`. -/
theorem exists_adjoinRoot_of_anisotropic_of_witness {k : Type u} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V] {d : ℕ} (hd : 2 ≤ d)
    {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d) (haniso : IsAnisotropic φ)
    {K : Type*} [Field K] [Algebra k K] (hn : 2 ≤ Module.finrank k K)
    (hcop : Nat.Coprime (Module.finrank k K) d)
    (hbad : badPartitions d (Module.finrank k K)
      (Module.finrank k K * d - Module.finrank k K - d) = ∅)
    (α : K) (hα : k⟮α⟯ = ⊤) (w : K ⊗[k] V) (hw0 : w ≠ 0) (hwev : evalScalar K φ w = 0) :
    ∃ p : Polynomial k,
      Irreducible p ∧ p.Monic ∧
      p.natDegree ∈ candidateDegrees d (Module.finrank k K) ∧
      Module.finrank k (AdjoinRoot p) = p.natDegree ∧
      IsIsotropicOver (AdjoinRoot p) φ := by
  classical
  let n := Module.finrank k K
  have : Module.Finite k K := Module.finite_of_finrank_pos (by omega)
  have hint : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  let f := minpoly k α
  have hf_irr : Irreducible f := minpoly.irreducible hint
  have hf_monic : f.Monic := minpoly.monic hint
  have hf_ne : f ≠ 0 := hf_irr.ne_zero
  have hf_deg : f.natDegree = n := by
    change (minpoly k α).natDegree = Module.finrank k K
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']
  have hf_pos : 0 < f.natDegree := by omega
  let e1 : AdjoinRoot f ≃ₐ[k] k⟮α⟯ := IntermediateField.adjoinRootEquivAdjoin k hint
  let e2 : k⟮α⟯ ≃ₐ[k] K :=
    (Subalgebra.equivOfEq _ _ (congrArg IntermediateField.toSubalgebra hα)).trans
      Subalgebra.topEquiv
  let e : K ≃ₐ[k] AdjoinRoot f := (e1.trans e2).symm
  let u : AdjoinRoot f ⊗[k] V := e.toLinearMap.rTensor V w
  have hu0 : u ≠ 0 := by
    intro hu
    apply hw0
    have hinj : Function.Injective (e.toLinearMap.rTensor V) :=
      Module.Flat.rTensor_preserves_injective_linearMap e.toLinearMap e.injective
    exact hinj (hu.trans (map_zero _).symm)
  have huev : evalScalar (AdjoinRoot f) φ u = 0 := by
    dsimp only [u]
    rw [show e.toLinearMap = (e : K →ₐ[k] AdjoinRoot f).toLinearMap from rfl,
      evalScalar_rTensor, hwev, map_zero]
  let b := Module.finBasis k V
  obtain ⟨s, hs_ne, hs_deg_lt, hf_dvd⟩ :=
    exists_reduced_polyVec_of_adjoinRoot_isotropic hf_monic hf_pos b u hu0 huev
  let evS := evalScalar (Polynomial k) φ s
  have hev_prop := natDegree_evalScalar_poly_eq_and_ne_zero b hφ haniso hs_ne
  have hev_ne : evS ≠ 0 := hev_prop.1
  have hev_deg : evS.natDegree = d * polyVecNatDegree b s := hev_prop.2
  let g := evS /ₘ f
  have hev_eq : f * g = evS := by
    have hrem : evS %ₘ f = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hf_monic).mpr hf_dvd
    have hdiv := Polynomial.modByMonic_add_div evS f
    rw [hrem, zero_add] at hdiv
    exact hdiv
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hev_ne
    rw [← hev_eq, hg0, mul_zero]
  have hdeg_sum : n + g.natDegree = d * polyVecNatDegree b s := by
    rw [← hf_deg, ← Polynomial.natDegree_mul hf_ne hg_ne, hev_eq, hev_deg]
  have hg_lt : g.natDegree < n * (d - 1) := by
    have hm_le : polyVecNatDegree b s ≤ n - 1 := by omega
    have hdm : d * polyVecNatDegree b s ≤ d * (n - 1) := Nat.mul_le_mul_left d hm_le
    have hmul : d * (n - 1) = n * d - d := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm d n]
    have hmul2 : n * (d - 1) = n * d - n := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hlt_cop := add_lt_mul_of_coprime hd hn hcop.symm
    omega
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hgz : g.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    rw [hgz, add_zero] at hdeg_sum
    have hdvd : d ∣ n := ⟨polyVecNatDegree b s, hdeg_sum⟩
    exact not_dvd_of_coprime_ge_two hd hcop.symm hdvd
  have hg_mem : g.natDegree ∈ degreeResidueSet d n :=
    mem_degreeResidueSet_of_dvd_add hd hg_lt ⟨polyVecNatDegree b s, by rw [← hdeg_sum]; ring⟩
  let F := UniqueFactorizationMonoid.normalizedFactors g
  have hF_prop : ∀ q ∈ F, Irreducible q ∧ q.Monic ∧ q ∣ g := fun q hq ↦
    (Polynomial.mem_normalizedFactors_iff hg_ne).mp hq
  have hF_sum : ∑ q ∈ F.toFinset, F.count q * q.natDegree = g.natDegree := by
    have hassoc : Associated F.prod g := UniqueFactorizationMonoid.prod_normalizedFactors hg_ne
    have hdeg_assoc : F.prod.natDegree = g.natDegree := by
      obtain ⟨u0, hu0_eq⟩ := hassoc
      have hFprod_ne : F.prod ≠ 0 := by
        intro h0
        apply hg_ne
        rw [← hu0_eq, h0, zero_mul]
      rw [← hu0_eq, Polynomial.natDegree_mul hFprod_ne u0.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u0.isUnit, add_zero]
    have h0_notMem : (0 : Polynomial k) ∉ F := fun h0 ↦ (hF_prop 0 h0).1.ne_zero rfl
    rw [← hdeg_assoc, Polynomial.natDegree_multiset_prod _ h0_notMem]
    exact sum_count_mul_eq_map_sum F Polynomial.natDegree
  let P : Nat.Partition g.natDegree :=
    { parts := F.toFinset.val.map fun q ↦ F.count q * q.natDegree
      parts_pos := by
        intro a ha
        rw [Multiset.mem_map] at ha
        obtain ⟨q, hq, rfl⟩ := ha
        have hqF : q ∈ F := Multiset.mem_toFinset.mp hq
        have hcnt : 0 < F.count q := Multiset.count_pos.mpr hqF
        have hq_prop := hF_prop q hqF
        have hq_deg : 0 < q.natDegree :=
          Nat.pos_of_ne_zero fun h0 ↦ hq_prop.1.not_isUnit
            (Polynomial.isUnit_iff_degree_eq_zero.mpr
              (by rw [Polynomial.degree_eq_natDegree hq_prop.1.ne_zero, h0]; rfl))
        exact Nat.mul_pos hcnt hq_deg
      parts_sum := hF_sum }
  obtain ⟨a, haP, hacop, handvd⟩ :=
    exists_good_part_of_mem_degreeResidueSet hd hn hcop.symm hbad hg_mem P
  have ha_map : a ∈ F.toFinset.val.map fun q ↦ F.count q * q.natDegree := haP
  rw [Multiset.mem_map] at ha_map
  obtain ⟨p, hp_fin, rfl⟩ := ha_map
  have hpF : p ∈ F := Multiset.mem_toFinset.mp hp_fin
  have hp_prop := hF_prop p hpF
  have hp_irr : Irreducible p := hp_prop.1
  have hp_monic : p.Monic := hp_prop.2.1
  have hp_cop_cnt : Nat.Coprime (F.count p) d := hacop.coprime_dvd_left (dvd_mul_right _ _)
  have hp_cop_deg : Nat.Coprime p.natDegree d := hacop.coprime_dvd_left (dvd_mul_left _ _)
  have hp_ndvd_deg : ¬ n ∣ p.natDegree := fun hdvd ↦ handvd (dvd_mul_of_dvd_right hdvd _)
  have hp_norm : normalize p = p :=
    (Polynomial.normalize_eq_self_iff_monic hp_irr.ne_zero).mpr hp_monic
  have hp_mult_g : multiplicity p g = F.count p := by
    rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hp_irr, hp_norm]
  have hp_ndvd_f : ¬ p ∣ f := by
    intro hpf
    have hassoc : Associated p f := hp_irr.associated_of_dvd hf_irr hpf
    have hdeg_eq : p.natDegree = f.natDegree := by
      obtain ⟨u0, hu0_eq⟩ := hassoc
      rw [← hu0_eq, Polynomial.natDegree_mul hp_irr.ne_zero u0.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u0.isUnit, add_zero]
    exact hp_ndvd_deg (by rw [hdeg_eq, hf_deg])
  have hp_mult_f : multiplicity p f = 0 := multiplicity_eq_zero_of_not_dvd hp_ndvd_f
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hp_mult_fg : multiplicity p (f * g) = multiplicity p g := by
    rw [multiplicity_mul hp_prime (hp_prime.finiteMultiplicity_mul
      (FiniteMultiplicity.of_prime_left hp_prime hf_ne)
      (FiniteMultiplicity.of_prime_left hp_prime hg_ne)), hp_mult_f, zero_add]
  have hcop_fg : Nat.Coprime (multiplicity p (f * g)) d := by
    rw [hp_mult_fg, hp_mult_g]
    exact hp_cop_cnt
  have hfg_deg : 0 < (f * g).natDegree := by
    rw [Polynomial.natDegree_mul hf_ne hg_ne]
    omega
  have hrep : ∃ u₀ ∈ representedSubmonoid (RatFunc k) φ,
      (u₀ : RatFunc k) = algebraMap k (RatFunc k) ((1 : kˣ) : k) *
        algebraMap (Polynomial k) (RatFunc k) (f * g) := by
    let ιRF := IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)
    let wRF : RatFunc k ⊗[k] V := ιRF.toLinearMap.rTensor V s
    have hwRF : evalScalar (RatFunc k) φ wRF =
        algebraMap (Polynomial k) (RatFunc k) (f * g) := by
      dsimp only [wRF]
      rw [evalScalar_rTensor, IsScalarTower.toAlgHom_apply, hev_eq]
    have hneRF : algebraMap (Polynomial k) (RatFunc k) (f * g) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (mul_ne_zero hf_ne hg_ne)
    let u₀ : (RatFunc k)ˣ := Units.mk0 (algebraMap (Polynomial k) (RatFunc k) (f * g)) hneRF
    refine ⟨u₀, mem_representedSubmonoid_of_evalScalar (w := wRF) ?_, ?_⟩
    · simp [u₀, hwRF]
    · simp [u₀]
  have hiso_p : IsIsotropicOver (AdjoinRoot p) φ :=
    isIsotropicOver_adjoinRoot_of_mem_representedSubmonoid hd hφ hfg_deg hrep hp_irr hcop_fg
  have hcand : p.natDegree ∈ candidateDegrees d n :=
    mem_candidateDegrees_of_dvd_part hd hn hcop.symm hg_mem P haP hacop
      (dvd_mul_left p.natDegree (F.count p)) hp_ndvd_deg
  have hrank : Module.finrank k (AdjoinRoot p) = p.natDegree := by
    let pb := AdjoinRoot.powerBasis hp_irr.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  exact ⟨p, hp_irr, hp_monic, hcand, hrank, hiso_p⟩

/-- **Theorem 3.6 (`\label{main}`)** of Balestrieri: let `φ` be a degree-`d ≥ 2` form on a
finite-dimensional `k`-vector space `V` that is isotropic over a simple extension `K / k` of degree
`n ≥ 2` coprime to `d`. If `badPartitions d n (n * d - n - d) = ∅`, then `φ` is isotropic over some
finite extension `L / k` whose degree `[L : k]` belongs to `candidateDegrees d n` (hence
`0 < [L : k] ≤ n * d - n - d`, `Nat.Coprime [L : k] d`, and `n ∤ [L : k]`). -/
theorem exists_isotropic_extension_of_simple_of_badPartitions_eq_empty {k : Type u} [Field k]
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] {d : ℕ} (hd : 2 ≤ d)
    {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d) {K : Type*} [Field K] [Algebra k K]
    (hsimple : IsSimpleExtension k K) (hn : 2 ≤ Module.finrank k K)
    (hcop : Nat.Coprime (Module.finrank k K) d)
    (hbad : badPartitions d (Module.finrank k K)
      (Module.finrank k K * d - Module.finrank k K - d) = ∅)
    (hiso : IsIsotropicOver K φ) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      Module.finrank k L ∈ candidateDegrees d (Module.finrank k K) ∧
      Nat.Coprime (Module.finrank k L) d ∧
      ¬ Module.finrank k K ∣ Module.finrank k L ∧
      Module.finrank k L ≤ Module.finrank k K * d - Module.finrank k K - d ∧
      IsIsotropicOver L φ := by
  let n := Module.finrank k K
  by_cases hiso_k : IsIsotropic φ
  · refine ⟨k, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_,
      (isIsotropicOver_self_iff φ).mpr hiso_k⟩
    · rw [Module.finrank_self]
      exact one_mem_candidateDegrees hd hn hcop.symm
    · rw [Module.finrank_self]
      exact Nat.coprime_one_left d
    · rw [Module.finrank_self]
      intro hdvd
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    · rw [Module.finrank_self]
      exact max_bound_pos_of_coprime hd hn hcop.symm
  · have haniso : IsAnisotropic φ := (not_isIsotropic_iff_isAnisotropic φ).mp hiso_k
    obtain ⟨α, hα⟩ := hsimple
    obtain ⟨w, hw0, hwev⟩ := (isIsotropicOver_iff K φ).mp hiso
    obtain ⟨p, hp_irr, -, hcand, hrank, hiso_p⟩ :=
      exists_adjoinRoot_of_anisotropic_of_witness hd hφ haniso hn hcop hbad α hα w hw0 hwev
    have hprops := mem_candidateDegrees_props hcand
    have : Fact (Irreducible p) := ⟨hp_irr⟩
    have hfin : Module.Finite k (AdjoinRoot p) :=
      Module.finite_of_finrank_pos (hrank.symm ▸ hprops.1)
    refine ⟨AdjoinRoot p, inferInstance, inferInstance, hfin, hrank.symm ▸ hcand,
      hrank.symm ▸ hprops.2.2.1, hrank.symm ▸ hprops.2.2.2, hrank.symm ▸ hprops.2.1, hiso_p⟩

end MainTheorem

section CorollariesAndRemark

universe u

/-- **Corollary 3.7 (`\label{32}`)**: any cubic form `φ` on a finite-dimensional `k`-vector space
that is isotropic over a quadratic extension `K / k` is already isotropic over `k`. -/
theorem cubic_isotropic_of_quadratic {k : Type u} [Field k] {V : Type*} [AddCommGroup V]
    [Module k V] [Module.Finite k V] {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree 3)
    {K : Type*} [Field K] [Algebra k K] (h2 : Module.finrank k K = 2)
    (hiso : IsIsotropicOver K φ) : IsIsotropic φ := by
  have hsimple : IsSimpleExtension k K :=
    isSimpleExtension_of_finrank_prime (h2 ▸ (by decide : Nat.Prime 2))
  have hbad : badPartitions 3 (Module.finrank k K)
      (Module.finrank k K * 3 - Module.finrank k K - 3) = ∅ := by
    rw [h2]
    exact badPartitions_three_two
  obtain ⟨L, hFL, hAL, -, hcand, -, -, -, hiso_L⟩ :=
    exists_isotropic_extension_of_simple_of_badPartitions_eq_empty (by decide : 2 ≤ 3) hφ
      hsimple (by omega) (by rw [h2]; decide) hbad hiso
  let _ := hFL
  let _ := hAL
  rw [h2, candidateDegrees_three_two, Finset.mem_singleton] at hcand
  exact (isIsotropicOver_iff_of_finrank_one hcand φ).mp hiso_L

/-- **Theorem 3.8 (`\label{34}`)**: any cubic form `φ` on a finite-dimensional `k`-vector space
that is isotropic over a simple degree-`4` extension `K / k` is isotropic over some finite extension
`L / k` of degree `1` or `5`. -/
theorem cubic_isotropic_deg_one_or_five_of_simple_quartic {k : Type u} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V] {φ : V →ₚₗ[k] k}
    (hφ : φ.IsHomogeneousOfDegree 3) {K : Type*} [Field K] [Algebra k K]
    (hsimple : IsSimpleExtension k K) (h4 : Module.finrank k K = 4)
    (hiso : IsIsotropicOver K φ) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧ (Module.finrank k L = 1 ∨ Module.finrank k L = 5) ∧
      IsIsotropicOver L φ := by
  have hbad : badPartitions 3 (Module.finrank k K)
      (Module.finrank k K * 3 - Module.finrank k K - 3) = ∅ := by
    rw [h4]
    exact badPartitions_three_four
  obtain ⟨L, hFL, hAL, hfinL, hcand, -, -, -, hiso_L⟩ :=
    exists_isotropic_extension_of_simple_of_badPartitions_eq_empty (by decide : 2 ≤ 3) hφ
      hsimple (by omega) (by rw [h4]; decide) hbad hiso
  let _ := hFL
  let _ := hAL
  rw [h4, candidateDegrees_three_four, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hcand
  rcases hcand with h1 | h2 | h5
  · exact ⟨L, hFL, hAL, hfinL, Or.inl h1, hiso_L⟩
  · have hiso_k : IsIsotropic φ := cubic_isotropic_of_quadratic hφ h2 hiso_L
    exact ⟨k, inferInstance, inferInstance, inferInstance, Or.inl (Module.finrank_self k),
      (isIsotropicOver_self_iff φ).mpr hiso_k⟩
  · exact ⟨L, hFL, hAL, hfinL, Or.inr h5, hiso_L⟩

/-- Non-simple quartic reduction (used in Corollary 1.3): if a cubic form `φ` is isotropic over a
non-simple degree-`4` extension `K / k`, then `φ` is already isotropic over `k`. -/
theorem cubic_isotropic_of_non_simple_quartic {k : Type*} [Field k] {V : Type*} [AddCommGroup V]
    [Module k V] [Module.Finite k V] {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree 3)
    {K : Type*} [Field K] [Algebra k K] (h4 : Module.finrank k K = 4)
    (hns : ¬ IsSimpleExtension k K) (hiso : IsIsotropicOver K φ) : IsIsotropic φ := by
  obtain ⟨α, hkα, hαK⟩ := finrank_tower_two_of_finrank_four_not_isSimpleExtension h4 hns
  have hiso_K' : IsIsotropicOver K (extendForm k⟮α⟯ φ) :=
    (isIsotropicOver_extendForm_iff k⟮α⟯ K φ).mpr hiso
  have hiso_mid : IsIsotropic (extendForm k⟮α⟯ φ) :=
    cubic_isotropic_of_quadratic (isHomogeneousOfDegree_extendForm k⟮α⟯ hφ) hαK hiso_K'
  have hiso_over_mid : IsIsotropicOver k⟮α⟯ φ := (isIsotropicOver_def k⟮α⟯ φ).mpr hiso_mid
  exact cubic_isotropic_of_quadratic hφ hkα hiso_over_mid

/-- **Corollary 3.10 (`\label{mainprime}`)** (including prime `d = 2` as well as odd primes
`d ≥ 3`): if `φ` is a degree-`d` homogeneous form (`d` prime) isotropic over an extension `K / k` of
prime degree `n` coprime to `d`, then `φ` is isotropic over a finite extension `L / k` with
`[L : k] ∈ candidateDegrees d n`, `Nat.Coprime [L : k] (n * d)`, and
`[L : k] ≤ n * d - n - d`. -/
theorem exists_isotropic_extension_of_prime_degrees {k : Type u} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V] {d : ℕ} (hd : d.Prime)
    {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d) {K : Type*} [Field K] [Algebra k K]
    (hn : (Module.finrank k K).Prime) (hcop : Nat.Coprime (Module.finrank k K) d)
    (hiso : IsIsotropicOver K φ) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      Module.finrank k L ∈ candidateDegrees d (Module.finrank k K) ∧
      Nat.Coprime (Module.finrank k L) (Module.finrank k K * d) ∧
      Module.finrank k L ≤ Module.finrank k K * d - Module.finrank k K - d ∧
      IsIsotropicOver L φ := by
  have hsimple : IsSimpleExtension k K := isSimpleExtension_of_finrank_prime hn
  have hbad := badPartitions_eq_empty_of_prime hd hn hcop.symm
  obtain ⟨L, hFL, hAL, hfinL, hcand, hcop_d, hndvd_n, hle, hiso_L⟩ :=
    exists_isotropic_extension_of_simple_of_badPartitions_eq_empty hd.two_le hφ hsimple
      hn.two_le hcop hbad hiso
  have hcop_n : Nat.Coprime (Module.finrank k L) (Module.finrank k K) :=
    (hn.coprime_iff_not_dvd.mpr hndvd_n).symm
  exact ⟨L, hFL, hAL, hfinL, hcand, hcop_n.mul_right hcop_d, hle, hiso_L⟩

/-- Exact identification of the scalar extension `evalScalar A φ` of a degree-`2` homogeneous
polynomial law `φ` with Roby's characteristic-free base change `charFreeBaseChange A Q` of the
corresponding quadratic form `Q`, in arbitrary characteristic. -/
theorem evalScalar_eq_charFreeBaseChange_of_degree_two {k : Type*} [CommRing k] {V : Type*}
    [AddCommGroup V] [Module k V] {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree 2)
    (A : Type*) [CommRing A] [Algebra k A] (x : A ⊗[k] V) :
    evalScalar A φ x =
      QuadraticForm.charFreeBaseChange A (QuadraticMap.homogeneousPolynomialLawTwoEquiv k V k
        ⟨φ, PolynomialLaw.mem_homogeneousSubmodule.mpr hφ⟩) x := by
  let φ0 : PolynomialLaw.homogeneousSubmodule k V k 2 :=
    ⟨φ, PolynomialLaw.mem_homogeneousSubmodule.mpr hφ⟩
  let Q : QuadraticForm k V := QuadraticMap.homogeneousPolynomialLawTwoEquiv k V k φ0
  let Q₁ : QuadraticMap k V A := (Algebra.linearMap k A).compQuadraticMap Q
  let φA : (A ⊗[k] V) →ₚₗ[A] A := extendForm A φ
  have hφA : φA.IsHomogeneousOfDegree 2 := isHomogeneousOfDegree_extendForm A hφ
  let φA0 : PolynomialLaw.homogeneousSubmodule A (A ⊗[k] V) A 2 :=
    ⟨φA, PolynomialLaw.mem_homogeneousSubmodule.mpr hφA⟩
  let QA : QuadraticForm A (A ⊗[k] V) :=
    QuadraticMap.homogeneousPolynomialLawTwoEquiv A (A ⊗[k] V) A φA0
  have hQA_eq : QA = Q₁.extendScalars A := by
    rw [QuadraticMap.eq_extendScalars_iff]
    intro v
    rw [QuadraticMap.homogeneousPolynomialLawTwoEquiv_apply]
    dsimp only [φA0, φA]
    rw [ground_extendForm, evalScalar_tmul A hφ, one_pow, one_mul]
    exact congrArg (algebraMap k A)
      (QuadraticMap.homogeneousPolynomialLawTwoEquiv_apply φ0 v).symm
  have hQB_eq : QuadraticForm.charFreeBaseChange A Q = Q₁.extendScalars A := by
    rw [QuadraticMap.eq_extendScalars_iff]
    intro v
    exact QuadraticForm.charFreeBaseChange_one_tmul Q v
  have hQ_eq : QA = QuadraticForm.charFreeBaseChange A Q := hQA_eq.trans hQB_eq.symm
  calc
    evalScalar A φ x = (extendForm A φ).ground x := (ground_extendForm A φ x).symm
    _ = QA x := (QuadraticMap.homogeneousPolynomialLawTwoEquiv_apply φA0 x).symm
    _ = QuadraticForm.charFreeBaseChange A Q x := congrArg (fun q ↦ q x) hQ_eq

/-- **Springer's Odd-Degree Theorem for degree-`2` polynomial laws** (`L382-383`, Remark 1.4),
valid in arbitrary characteristic (including characteristic `2`): a degree-`2` form `φ` is isotropic
over a finite odd-degree extension `K / k` iff it is already isotropic over `k`. -/
theorem isIsotropicOver_iff_of_odd_finrank_degree_two {k : Type*} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree 2)
    {K : Type*} [Field K] [Algebra k K] (hodd : Odd (Module.finrank k K)) :
    IsIsotropicOver K φ ↔ IsIsotropic φ := by
  have : FiniteDimensional k K := Module.finite_of_finrank_pos hodd.pos
  let φ0 : PolynomialLaw.homogeneousSubmodule k V k 2 :=
    ⟨φ, PolynomialLaw.mem_homogeneousSubmodule.mpr hφ⟩
  let Q : QuadraticForm k V := QuadraticMap.homogeneousPolynomialLawTwoEquiv k V k φ0
  have hQ_aniso : Q.Anisotropic ↔ IsAnisotropic φ := by
    rw [isAnisotropic_iff]
    constructor
    · intro hQ v hv
      apply hQ v
      rwa [QuadraticMap.homogeneousPolynomialLawTwoEquiv_apply]
    · intro haniso v hv
      apply haniso v
      rwa [← QuadraticMap.homogeneousPolynomialLawTwoEquiv_apply φ0 v]
  have hQK_aniso :
      (QuadraticForm.charFreeBaseChange K Q).Anisotropic ↔ IsAnisotropicOver K φ := by
    rw [isAnisotropicOver_iff]
    constructor
    · intro hQK v hv
      apply hQK v
      rwa [← evalScalar_eq_charFreeBaseChange_of_degree_two hφ K v]
    · intro haniso v hv
      apply haniso v
      rwa [evalScalar_eq_charFreeBaseChange_of_degree_two hφ K v]
  rw [← not_isAnisotropic_iff_isIsotropic, ← not_isAnisotropicOver_iff_isIsotropicOver,
    ← hQ_aniso, ← hQK_aniso, QuadraticForm.anisotropic_charFreeBaseChange_iff_of_odd_finrank hodd]

/-- **Remark 1.4 (`L422-423`)**: symmetric distinct-prime theorem combining Corollary 3.10 for odd
primes `d ≥ 3` with Springer's theorem for `d = 2` (taking `L = k` when `d = 2`). -/
theorem exists_isotropic_extension_of_distinct_primes_symmetric {k : Type u} [Field k]
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] {d : ℕ} (hd : d.Prime)
    {φ : V →ₚₗ[k] k} (hφ : φ.IsHomogeneousOfDegree d) {K : Type*} [Field K] [Algebra k K]
    (hn : (Module.finrank k K).Prime) (hne : d ≠ Module.finrank k K)
    (hiso : IsIsotropicOver K φ) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      Module.Finite k L ∧
      Module.finrank k L ∈ candidateDegrees d (Module.finrank k K) ∧
      Nat.Coprime (Module.finrank k L) (Module.finrank k K * d) ∧
      Module.finrank k L ≤ Module.finrank k K * d - Module.finrank k K - d ∧
      IsIsotropicOver L φ := by
  have hcop : Nat.Coprime (Module.finrank k K) d :=
    (Nat.coprime_primes hn hd).mpr hne.symm
  by_cases hd2 : d = 2
  · subst hd2
    have hn_ge3 : 3 ≤ Module.finrank k K := by
      have hn2 := hn.two_le
      omega
    have hodd : Odd (Module.finrank k K) :=
      hn.odd_of_ne_two (fun h ↦ hne h.symm)
    have hiso_k : IsIsotropic φ :=
      (isIsotropicOver_iff_of_odd_finrank_degree_two hφ hodd).mp hiso
    refine ⟨k, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_,
      (isIsotropicOver_self_iff φ).mpr hiso_k⟩
    · rw [Module.finrank_self]
      exact one_mem_candidateDegrees (by decide) hn.two_le hcop.symm
    · rw [Module.finrank_self]
      exact Nat.coprime_one_left _
    · rw [Module.finrank_self]
      omega
  · exact exists_isotropic_extension_of_prime_degrees hd hφ hn hcop hiso

end CorollariesAndRemark

end Papers.arxiv_2304_04562
