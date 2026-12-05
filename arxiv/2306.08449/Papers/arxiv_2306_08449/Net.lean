module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Papers.arxiv_2306_08449.Poset
public import TauCeti.Analysis.VonNeumannAlgebra.Lattice

import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Observable Net and Reference Representation

Formalization of Section 2.2 of *Where Charged Sectors are Localizable:
A Viewpoint from Covariant Cohomology* (`arXiv:2306.08449`), under standard Lean axioms.

## Main declarations

* `ObservableNet`, `ObservableNet.ofGroupCovariance`
* `ObservableNet.globalVN`, `ObservableNet.globalCStar`, `ObservableNet.complementAlg`,
  `ObservableNet.mem_alg_of_commute_perp`, `ObservableNet.eq_smul_one_of_forall_mem_alg`
* `ObservableNet.repOp`, `ObservableNet.aut`, `ObservableNet.autInv`, `ObservableNet.autEquiv`
* `ObservableNet.HasNonTrivialLocalAlgebras`, `ObservableNet.exists_cuntz_pair_of_borchers`
-/

@[expose] public section

namespace Papers.arxiv_2306_08449

universe uK uP uH

/-! ### Observable net structure -/

/-- An observable net `𝒜_K : K → VonNeumannAlgebra H` over a causal poset `K` equipped with a
unitary representation `rep : P →* unitary (H →L[ℂ] H)` of the symmetry monoid `P`, satisfying
isotony, causality, `P`-covariance, factoriality, the Borchers property, and relative Haag
duality. -/
structure ObservableNet (K : Type uK) (P : Type uP) (H : Type uH)
    [CausalPoset K] [Monoid P] [CausalSymmetry K P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Assignment `o ↦ 𝒜(o)` of local von Neumann algebras. -/
  alg : K → VonNeumannAlgebra H
  /-- Isotony: `o ≤ a` implies `𝒜(o) ⊆ 𝒜(a)`. -/
  isotony : ∀ {o a : K}, o ≤ a → alg o ≤ alg a
  /-- Causality: `o ⊥ a` implies `𝒜(o) ⊆ 𝒜(a)'`. -/
  causality : ∀ {o a : K}, CausalPoset.perp o a → alg o ≤ (alg a).commutant
  /-- Unitary symmetry representation `U : P →* U(B(H))`. -/
  rep : P →* unitary (H →L[ℂ] H)
  /-- `P`-covariance: `U(g) A U(g)^* ∈ 𝒜(g • o) ↔ A ∈ 𝒜(o)`. -/
  covariant : ∀ (g : P) (o : K) (A : H →L[ℂ] H),
    ((rep g : H →L[ℂ] H) * A * star (rep g : H →L[ℂ] H)) ∈ alg (g • o) ↔ A ∈ alg o
  /-- Factoriality: the global von Neumann algebra `𝒜(K)''` is a factor. -/
  factoriality : (⨆ o : K, alg o).IsFactor
  /-- Borchers property: for `o ⊂ a` and any nonzero projection `E ∈ 𝒜(o)`, there exists an
  isometry `V ∈ 𝒜(a)` with `V V^* = E`. -/
  borchers : ∀ {o a : K}, CausalPoset.strictRel o a → ∀ E ∈ alg o,
    IsStarProjection E → E ≠ 0 → ∃ V ∈ alg a, star V * V = 1 ∧ V * star V = E
  /-- Relative Haag duality: `𝒜(o) = 𝒜(K)'' ∩ 𝒜(o^⊥)'` for all `o ∈ K`. -/
  relativeHaagDuality : ∀ o : K,
    alg o = (⨆ x : K, alg x) ⊓ ⨅ a : { a : K // CausalPoset.perp a o }, (alg a.1).commutant

/-- Convenience constructor for `ObservableNet` when `P` is a `Group`, deriving the two-sided
covariance equivalence from the forward inclusion `U(g) 𝒜(o) U(g)^* ⊆ 𝒜(g • o)`. -/
def ObservableNet.ofGroupCovariance
    {K : Type uK} {P : Type uP} {H : Type uH}
    [CausalPoset K] [Group P] [CausalSymmetry K P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (alg : K → VonNeumannAlgebra H)
    (isotony : ∀ {o a : K}, o ≤ a → alg o ≤ alg a)
    (causality : ∀ {o a : K}, CausalPoset.perp o a → alg o ≤ (alg a).commutant)
    (rep : P →* unitary (H →L[ℂ] H))
    (covariant_fwd : ∀ (g : P) (o : K) (A : H →L[ℂ] H),
      A ∈ alg o → ((rep g : H →L[ℂ] H) * A * star (rep g : H →L[ℂ] H)) ∈ alg (g • o))
    (factoriality : (⨆ o : K, alg o).IsFactor)
    (borchers : ∀ {o a : K}, CausalPoset.strictRel o a → ∀ E ∈ alg o,
      IsStarProjection E → E ≠ 0 → ∃ V ∈ alg a, star V * V = 1 ∧ V * star V = E)
    (relativeHaagDuality : ∀ o : K,
      alg o = (⨆ x : K, alg x) ⊓ ⨅ a : { a : K // CausalPoset.perp a o }, (alg a.1).commutant) :
    ObservableNet K P H where
  alg := alg
  isotony := isotony
  causality := causality
  rep := rep
  covariant g o A := by
    refine ⟨fun h => ?_, covariant_fwd g o A⟩
    have hinv := covariant_fwd g⁻¹ (g • o) _ h
    rw [inv_smul_smul] at hinv
    have hrep_inv : (rep g⁻¹ : H →L[ℂ] H) = star (rep g : H →L[ℂ] H) := by
      rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]
    have hconj : (rep g⁻¹ : H →L[ℂ] H) * ((rep g : H →L[ℂ] H) * A * star (rep g : H →L[ℂ] H)) *
        star (rep g⁻¹ : H →L[ℂ] H) = A := by
      rw [hrep_inv, star_star]
      calc star (rep g : H →L[ℂ] H) * ((rep g : H →L[ℂ] H) * A * star (rep g : H →L[ℂ] H)) *
          (rep g : H →L[ℂ] H)
        _ = (star (rep g : H →L[ℂ] H) * (rep g : H →L[ℂ] H)) * A *
            (star (rep g : H →L[ℂ] H) * (rep g : H →L[ℂ] H)) := by simp only [mul_assoc]
        _ = A := by simp only [Unitary.coe_star_mul_self, one_mul, mul_one]
    rwa [hconj] at hinv
  factoriality := factoriality
  borchers := borchers
  relativeHaagDuality := relativeHaagDuality

namespace ObservableNet

section GlobalAndDuality

variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (net : ObservableNet K P H)

/-- The global von Neumann algebra `𝒜(K)'' = ⋁_{o ∈ K} 𝒜(o)`. -/
noncomputable def globalVN : VonNeumannAlgebra H := ⨆ o : K, net.alg o

theorem globalVN_def : net.globalVN = ⨆ o : K, net.alg o := rfl

theorem alg_le_globalVN (o : K) : net.alg o ≤ net.globalVN := le_iSup net.alg o

theorem mem_globalVN_of_mem {o : K} {A : H →L[ℂ] H} (hA : A ∈ net.alg o) :
    A ∈ net.globalVN :=
  net.alg_le_globalVN o hA

/-- The global `C^*`-algebra `𝒜(K)` generated by `⋃_{o ∈ K} 𝒜(o)`. -/
noncomputable def globalCStar : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ (⋃ o : K, (net.alg o : Set (H →L[ℂ] H)))).topologicalClosure

theorem globalCStar_def :
    net.globalCStar =
      (StarAlgebra.adjoin ℂ (⋃ o : K, (net.alg o : Set (H →L[ℂ] H)))).topologicalClosure :=
  rfl

theorem isClosed_globalCStar : IsClosed (net.globalCStar : Set (H →L[ℂ] H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem alg_le_globalCStar (o : K) : (net.alg o).toStarSubalgebra ≤ net.globalCStar :=
  fun _ hx => StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_iUnion.mpr ⟨o, hx⟩))

theorem mem_globalCStar_of_mem {o : K} {A : H →L[ℂ] H} (hA : A ∈ net.alg o) :
    A ∈ net.globalCStar :=
  net.alg_le_globalCStar o hA

theorem globalCStar_le_globalVN : net.globalCStar ≤ net.globalVN.toStarSubalgebra :=
  StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le (Set.iUnion_subset fun o => net.alg_le_globalVN o))
    net.globalVN.isClosed

theorem mem_globalVN_of_mem_globalCStar {A : H →L[ℂ] H} (hA : A ∈ net.globalCStar) :
    A ∈ net.globalVN :=
  net.globalCStar_le_globalVN hA

theorem adjoin_globalCStar_eq_globalVN :
    VonNeumannAlgebra.adjoin (net.globalCStar : Set (H →L[ℂ] H)) = net.globalVN := by
  refine le_antisymm (VonNeumannAlgebra.adjoin_le_iff.mpr net.globalCStar_le_globalVN) ?_
  rw [globalVN_def, VonNeumannAlgebra.iSup_eq_adjoin]
  exact VonNeumannAlgebra.adjoin_mono
    (Set.iUnion_subset fun o => net.alg_le_globalCStar o)

/-- The causal-complement commutant algebra `𝒜(o^⊥)' = ⋂_{a ⊥ o} 𝒜(a)'`. -/
noncomputable def complementAlg (o : K) : VonNeumannAlgebra H :=
  ⨅ a : { a : K // CausalPoset.perp a o }, (net.alg a.1).commutant

theorem complementAlg_def (o : K) :
    net.complementAlg o = ⨅ a : { a : K // CausalPoset.perp a o }, (net.alg a.1).commutant :=
  rfl

@[simp]
theorem mem_complementAlg_iff {o : K} {A : H →L[ℂ] H} :
    A ∈ net.complementAlg o ↔ ∀ a : K, CausalPoset.perp a o → A ∈ (net.alg a).commutant := by
  simp only [complementAlg_def, VonNeumannAlgebra.mem_iInf, Subtype.forall]

theorem mem_complementAlg_iff_comm {o : K} {A : H →L[ℂ] H} :
    A ∈ net.complementAlg o ↔
      ∀ a : K, CausalPoset.perp a o → ∀ B ∈ net.alg a, A * B = B * A := by
  simp only [mem_complementAlg_iff, VonNeumannAlgebra.mem_commutant_iff, eq_comm]

theorem commutant_complementAlg (o : K) :
    (net.complementAlg o).commutant = ⨆ a : { a : K // CausalPoset.perp a o }, net.alg a.1 := by
  simp only [complementAlg_def, VonNeumannAlgebra.commutant_iInf,
    VonNeumannAlgebra.commutant_commutant]

theorem alg_eq_globalVN_inf_complementAlg (o : K) :
    net.alg o = net.globalVN ⊓ net.complementAlg o :=
  net.relativeHaagDuality o

theorem mem_commutant_of_perp {o a : K} (h : CausalPoset.perp o a) {A : H →L[ℂ] H}
    (hA : A ∈ net.alg o) : A ∈ (net.alg a).commutant :=
  net.causality h hA

theorem causality_comm {o a : K} (h : CausalPoset.perp o a) {A B : H →L[ℂ] H}
    (hA : A ∈ net.alg o) (hB : B ∈ net.alg a) : A * B = B * A :=
  (VonNeumannAlgebra.mem_commutant_iff.mp (net.causality h hA) B hB).symm

/-- Relative Haag duality membership criterion: an operator in `𝒜(K)''` commuting with `𝒜(a)`
for every `a ⊥ o` belongs to `𝒜(o)`. -/
theorem mem_alg_of_commute_perp {o : K} {A : H →L[ℂ] H}
    (hglobal : A ∈ net.globalVN)
    (hcomm : ∀ a : K, CausalPoset.perp a o → ∀ B ∈ net.alg a, A * B = B * A) :
    A ∈ net.alg o := by
  rw [net.alg_eq_globalVN_inf_complementAlg o, VonNeumannAlgebra.mem_inf]
  exact ⟨hglobal, net.mem_complementAlg_iff_comm.mpr hcomm⟩

theorem mem_alg_iff_mem_globalVN_and_commute_perp {o : K} {A : H →L[ℂ] H} :
    A ∈ net.alg o ↔
      A ∈ net.globalVN ∧ ∀ a : K, CausalPoset.perp a o → ∀ B ∈ net.alg a, A * B = B * A := by
  refine ⟨fun h => ⟨net.mem_globalVN_of_mem h, fun a ha B hB =>
    net.causality_comm (CausalPoset.perp_symm ha) h hB⟩,
    fun ⟨h1, h2⟩ => net.mem_alg_of_commute_perp h1 h2⟩

theorem globalVN_center_eq_bot : net.globalVN.center = ⊥ :=
  (VonNeumannAlgebra.isFactor_iff).mp net.factoriality

/-- By factoriality of `𝒜(K)''`, any operator in `𝒜(K)'' ∩ 𝒜(K)'` is a scalar multiple of the
identity. -/
theorem eq_smul_one_of_mem_globalVN_commutant {τ : H →L[ℂ] H}
    (hglobal : τ ∈ net.globalVN) (hcomm : τ ∈ net.globalVN.commutant) :
    ∃ c : ℂ, τ = c • (1 : H →L[ℂ] H) := by
  have hbot : τ ∈ (⊥ : VonNeumannAlgebra H) := by
    rw [← net.globalVN_center_eq_bot, VonNeumannAlgebra.mem_center_iff]
    exact ⟨hglobal, hcomm⟩
  obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp hbot
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩

/-- An operator in `𝒜(K)''` that commutes with every local algebra `𝒜(a)` is a scalar multiple
of the identity. -/
theorem eq_smul_one_of_mem_all_commutant {τ : H →L[ℂ] H}
    (hglobal : τ ∈ net.globalVN)
    (hcomm : ∀ a : K, ∀ B ∈ net.alg a, τ * B = B * τ) :
    ∃ c : ℂ, τ = c • (1 : H →L[ℂ] H) := by
  refine net.eq_smul_one_of_mem_globalVN_commutant hglobal ?_
  rw [globalVN_def, VonNeumannAlgebra.commutant_iSup, VonNeumannAlgebra.mem_iInf]
  intro a
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro B hB
  exact (hcomm a B hB).symm

/-- Any operator belonging to every local algebra `𝒜(o)` is a scalar multiple of the identity. -/
theorem eq_smul_one_of_forall_mem_alg {τ : H →L[ℂ] H} (hmem : ∀ o : K, τ ∈ net.alg o) :
    ∃ c : ℂ, τ = c • (1 : H →L[ℂ] H) := by
  have hglobal : τ ∈ net.globalVN := net.mem_globalVN_of_mem (hmem CausalPoset.nonempty.some)
  refine net.eq_smul_one_of_mem_all_commutant hglobal fun a B hB => ?_
  obtain ⟨o, hao⟩ := CausalPoset.exists_perp a
  exact net.causality_comm (CausalPoset.perp_symm hao) (hmem o) hB

end GlobalAndDuality

/-! ### Symmetry representation and automorphisms -/

section SymmetryAutomorphisms

variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (net : ObservableNet K P H)

/-- The unitary operator `U(g) ∈ B(H)` representing `g ∈ P`. -/
def repOp (g : P) : H →L[ℂ] H := (net.rep g : H →L[ℂ] H)

theorem repOp_def (g : P) : net.repOp g = (net.rep g : H →L[ℂ] H) := rfl

@[simp]
theorem repOp_mem_unitary (g : P) : net.repOp g ∈ unitary (H →L[ℂ] H) :=
  (net.rep g).2

@[simp]
theorem repOp_one : net.repOp (1 : P) = 1 := by
  simp [repOp_def]

@[simp]
theorem repOp_mul (g h : P) : net.repOp (g * h) = net.repOp g * net.repOp h := by
  simp [repOp_def]

theorem star_repOp_mul_self (g : P) : star (net.repOp g) * net.repOp g = 1 :=
  Unitary.coe_star_mul_self (net.rep g)

theorem repOp_mul_star (g : P) : net.repOp g * star (net.repOp g) = 1 :=
  Unitary.coe_mul_star_self (net.rep g)

@[simp]
theorem norm_repOp [Nontrivial H] (g : P) : ‖net.repOp g‖ = 1 :=
  CStarRing.norm_coe_unitary (net.rep g)

/-- The symmetry automorphism `α_g(A) = U(g) A U(g)^*` on `B(H)`. -/
noncomputable def aut (g : P) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  net.repOp g * A * star (net.repOp g)

/-- The inverse symmetry automorphism `α_g⁻¹(A) = U(g)^* A U(g)` on `B(H)`. -/
noncomputable def autInv (g : P) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  star (net.repOp g) * A * net.repOp g

theorem aut_def (g : P) (A : H →L[ℂ] H) :
    net.aut g A = net.repOp g * A * star (net.repOp g) :=
  rfl

theorem autInv_def (g : P) (A : H →L[ℂ] H) :
    net.autInv g A = star (net.repOp g) * A * net.repOp g :=
  rfl

/-- `α_g` bundled as a `⋆`-algebra equivalence on `B(H)`. -/
noncomputable def autEquiv (g : P) : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
  Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (net.rep g)

@[simp]
theorem autEquiv_apply (g : P) (A : H →L[ℂ] H) : net.autEquiv g A = net.aut g A := rfl

@[simp]
theorem autEquiv_symm_apply (g : P) (A : H →L[ℂ] H) :
    (net.autEquiv g).symm A = net.autInv g A :=
  rfl

@[simp]
theorem aut_one (A : H →L[ℂ] H) : net.aut (1 : P) A = A := by
  simp [aut_def]

@[simp]
theorem autInv_one (A : H →L[ℂ] H) : net.autInv (1 : P) A = A := by
  simp [autInv_def]

@[simp]
theorem aut_mul (σ g : P) (A : H →L[ℂ] H) : net.aut (σ * g) A = net.aut σ (net.aut g A) := by
  simp only [aut_def, repOp_mul, star_mul, mul_assoc]

@[simp]
theorem autInv_mul (σ g : P) (A : H →L[ℂ] H) :
    net.autInv (σ * g) A = net.autInv g (net.autInv σ A) := by
  simp only [autInv_def, repOp_mul, star_mul, mul_assoc]

@[simp]
theorem aut_autInv (g : P) (A : H →L[ℂ] H) : net.aut g (net.autInv g A) = A :=
  (net.autEquiv g).apply_symm_apply A

@[simp]
theorem autInv_aut (g : P) (A : H →L[ℂ] H) : net.autInv g (net.aut g A) = A :=
  (net.autEquiv g).symm_apply_apply A

@[simp]
theorem aut_zero (g : P) : net.aut g 0 = 0 :=
  map_zero (net.autEquiv g)

@[simp]
theorem aut_one_op (g : P) : net.aut g 1 = 1 :=
  map_one (net.autEquiv g)

@[simp]
theorem aut_add (g : P) (A B : H →L[ℂ] H) : net.aut g (A + B) = net.aut g A + net.aut g B :=
  map_add (net.autEquiv g) A B

@[simp]
theorem aut_neg (g : P) (A : H →L[ℂ] H) : net.aut g (-A) = -net.aut g A :=
  map_neg (net.autEquiv g) A

@[simp]
theorem aut_sub (g : P) (A B : H →L[ℂ] H) : net.aut g (A - B) = net.aut g A - net.aut g B :=
  map_sub (net.autEquiv g) A B

@[simp]
theorem aut_smul (g : P) (c : ℂ) (A : H →L[ℂ] H) : net.aut g (c • A) = c • net.aut g A :=
  map_smul (net.autEquiv g) c A

@[simp]
theorem aut_star (g : P) (A : H →L[ℂ] H) : net.aut g (star A) = star (net.aut g A) :=
  map_star (net.autEquiv g) A

@[simp]
theorem aut_mul_op (g : P) (A B : H →L[ℂ] H) :
    net.aut g (A * B) = net.aut g A * net.aut g B :=
  map_mul (net.autEquiv g) A B

@[simp]
theorem autInv_zero (g : P) : net.autInv g 0 = 0 :=
  map_zero (net.autEquiv g).symm

@[simp]
theorem autInv_one_op (g : P) : net.autInv g 1 = 1 :=
  map_one (net.autEquiv g).symm

@[simp]
theorem autInv_add (g : P) (A B : H →L[ℂ] H) :
    net.autInv g (A + B) = net.autInv g A + net.autInv g B :=
  map_add (net.autEquiv g).symm A B

@[simp]
theorem autInv_neg (g : P) (A : H →L[ℂ] H) : net.autInv g (-A) = -net.autInv g A :=
  map_neg (net.autEquiv g).symm A

@[simp]
theorem autInv_sub (g : P) (A B : H →L[ℂ] H) :
    net.autInv g (A - B) = net.autInv g A - net.autInv g B :=
  map_sub (net.autEquiv g).symm A B

@[simp]
theorem autInv_smul (g : P) (c : ℂ) (A : H →L[ℂ] H) :
    net.autInv g (c • A) = c • net.autInv g A :=
  map_smul (net.autEquiv g).symm c A

@[simp]
theorem autInv_star (g : P) (A : H →L[ℂ] H) :
    net.autInv g (star A) = star (net.autInv g A) :=
  map_star (net.autEquiv g).symm A

@[simp]
theorem autInv_mul_op (g : P) (A B : H →L[ℂ] H) :
    net.autInv g (A * B) = net.autInv g A * net.autInv g B :=
  map_mul (net.autEquiv g).symm A B

@[simp]
theorem norm_aut (g : P) (A : H →L[ℂ] H) : ‖net.aut g A‖ = ‖A‖ := by
  rw [aut_def, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (net.repOp_mem_unitary g)),
    CStarRing.norm_mem_unitary_mul _ (net.repOp_mem_unitary g)]

@[simp]
theorem norm_autInv (g : P) (A : H →L[ℂ] H) : ‖net.autInv g A‖ = ‖A‖ := by
  rw [autInv_def, CStarRing.norm_mul_mem_unitary _ (net.repOp_mem_unitary g),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (net.repOp_mem_unitary g))]

theorem aut_injective (g : P) : Function.Injective (net.aut g) :=
  (net.autEquiv g).injective

theorem autInv_injective (g : P) : Function.Injective (net.autInv g) :=
  (net.autEquiv g).symm.injective

@[simp]
theorem aut_mem_unitary_iff {g : P} {A : H →L[ℂ] H} :
    net.aut g A ∈ unitary (H →L[ℂ] H) ↔ A ∈ unitary (H →L[ℂ] H) :=
  ⟨fun h => by simpa only [autEquiv_symm_apply, autInv_aut] using
    Unitary.map_mem (net.autEquiv g).symm h,
    fun h => Unitary.map_mem (net.autEquiv g) h⟩

@[simp]
theorem autInv_mem_unitary_iff {g : P} {A : H →L[ℂ] H} :
    net.autInv g A ∈ unitary (H →L[ℂ] H) ↔ A ∈ unitary (H →L[ℂ] H) :=
  ⟨fun h => by simpa only [autEquiv_apply, aut_autInv] using Unitary.map_mem (net.autEquiv g) h,
    fun h => Unitary.map_mem (net.autEquiv g).symm h⟩

@[simp]
theorem aut_isStarProjection_iff {g : P} {E : H →L[ℂ] H} :
    IsStarProjection (net.aut g E) ↔ IsStarProjection E :=
  ⟨fun h => by simpa only [autEquiv_symm_apply, autInv_aut] using h.map (net.autEquiv g).symm,
    fun h => h.map (net.autEquiv g)⟩

@[simp]
theorem autInv_isStarProjection_iff {g : P} {E : H →L[ℂ] H} :
    IsStarProjection (net.autInv g E) ↔ IsStarProjection E :=
  ⟨fun h => by simpa only [autEquiv_apply, aut_autInv] using h.map (net.autEquiv g),
    fun h => h.map (net.autEquiv g).symm⟩

@[simp]
theorem aut_mem_alg_iff (g : P) (o : K) (A : H →L[ℂ] H) :
    net.aut g A ∈ net.alg (g • o) ↔ A ∈ net.alg o :=
  net.covariant g o A

@[simp]
theorem autInv_mem_alg_iff (g : P) (o : K) (A : H →L[ℂ] H) :
    net.autInv g A ∈ net.alg o ↔ A ∈ net.alg (g • o) := by
  rw [← aut_mem_alg_iff net g o (net.autInv g A), aut_autInv]

theorem aut_mem_alg {g : P} {o : K} {A : H →L[ℂ] H} (hA : A ∈ net.alg o) :
    net.aut g A ∈ net.alg (g • o) :=
  (net.aut_mem_alg_iff g o A).mpr hA

theorem autInv_mem_alg {g : P} {o : K} {A : H →L[ℂ] H} (hA : A ∈ net.alg (g • o)) :
    net.autInv g A ∈ net.alg o :=
  (net.autInv_mem_alg_iff g o A).mpr hA

theorem aut_mem_globalVN {g : P} {A : H →L[ℂ] H} (hA : A ∈ net.globalVN) :
    net.aut g A ∈ net.globalVN := by
  rw [globalVN_def, VonNeumannAlgebra.iSup_eq_adjoin] at hA ⊢
  refine VonNeumannAlgebra.conj_mem_adjoin (net.repOp_mem_unitary g) ?_ hA
  rintro x hx
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hx ⊢
  obtain ⟨o, ho⟩ := hx
  exact ⟨g • o, net.aut_mem_alg ho⟩

@[simp]
theorem aut_commute_iff {g : P} {A B : H →L[ℂ] H} :
    Commute (net.aut g A) (net.aut g B) ↔ Commute A B :=
  ⟨fun h => net.aut_injective g (by simpa only [aut_mul_op] using h.eq),
    fun h => by rw [Commute, SemiconjBy, ← aut_mul_op, h.eq, aut_mul_op]⟩

@[simp]
theorem autInv_commute_iff {g : P} {A B : H →L[ℂ] H} :
    Commute (net.autInv g A) (net.autInv g B) ↔ Commute A B :=
  ⟨fun h => net.autInv_injective g (by simpa only [autInv_mul_op] using h.eq),
    fun h => by rw [Commute, SemiconjBy, ← autInv_mul_op, h.eq, autInv_mul_op]⟩

theorem aut_commute {g : P} {A B : H →L[ℂ] H} (h : Commute A B) :
    Commute (net.aut g A) (net.aut g B) :=
  net.aut_commute_iff.mpr h

theorem autInv_commute {g : P} {A B : H →L[ℂ] H} (h : Commute A B) :
    Commute (net.autInv g A) (net.autInv g B) :=
  net.autInv_commute_iff.mpr h

theorem aut_mem_commutant_iff (g : P) (o : K) (A : H →L[ℂ] H) :
    net.aut g A ∈ (net.alg (g • o)).commutant ↔ A ∈ (net.alg o).commutant := by
  simp only [VonNeumannAlgebra.mem_commutant_iff]
  refine ⟨fun h B hB => ?_, fun h B hB => ?_⟩
  · exact (net.aut_commute_iff.mp (h (net.aut g B) (net.aut_mem_alg hB))).eq
  · have hC : net.autInv g B * A = A * net.autInv g B := h (net.autInv g B) (net.autInv_mem_alg hB)
    simpa only [aut_mul_op, aut_autInv] using congrArg (net.aut g) hC

theorem autInv_mem_commutant_iff (g : P) (o : K) (A : H →L[ℂ] H) :
    net.autInv g A ∈ (net.alg o).commutant ↔ A ∈ (net.alg (g • o)).commutant := by
  rw [← net.aut_mem_commutant_iff g o (net.autInv g A), aut_autInv]

@[simp]
theorem aut_repOp (g : P) : net.aut g (net.repOp g) = net.repOp g := by
  simp [aut_def, mul_assoc]

@[simp]
theorem autInv_repOp (g : P) : net.autInv g (net.repOp g) = net.repOp g := by
  simp [autInv_def]

theorem aut_mul_repOp (g : P) (A : H →L[ℂ] H) :
    net.aut g A * net.repOp g = net.repOp g * A := by
  simp [aut_def, mul_assoc]

theorem repOp_mul_autInv (g : P) (A : H →L[ℂ] H) :
    net.repOp g * net.autInv g A = A * net.repOp g := by
  simp [autInv_def, ← mul_assoc]

theorem star_repOp_mul_aut (g : P) (A : H →L[ℂ] H) :
    star (net.repOp g) * net.aut g A = A * star (net.repOp g) := by
  simp [aut_def, ← mul_assoc]

theorem autInv_mul_star_repOp (g : P) (A : H →L[ℂ] H) :
    net.autInv g A * star (net.repOp g) = star (net.repOp g) * A := by
  simp [autInv_def, mul_assoc]

end SymmetryAutomorphisms

section GroupSymmetry

variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Group P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (net : ObservableNet K P H)

@[simp]
theorem repOp_inv (g : P) : net.repOp g⁻¹ = star (net.repOp g) := by
  rw [repOp_def, map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, repOp_def]

@[simp]
theorem aut_inv (g : P) (A : H →L[ℂ] H) : net.aut g⁻¹ A = net.autInv g A := by
  simp [aut_def, autInv_def]

@[simp]
theorem autInv_inv (g : P) (A : H →L[ℂ] H) : net.autInv g⁻¹ A = net.aut g A := by
  simp [aut_def, autInv_def]

theorem autInv_mem_globalVN {g : P} {A : H →L[ℂ] H} (hA : A ∈ net.globalVN) :
    net.autInv g A ∈ net.globalVN := by
  rw [← net.aut_inv g A]
  exact net.aut_mem_globalVN hA

end GroupSymmetry

/-! ### Non-trivial local algebras and Cuntz pairs -/

section CuntzPairs

variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (net : ObservableNet K P H)

/-- Predicate stating that every local von Neumann algebra `𝒜(o)` contains a nontrivial
orthogonal projection (`E ≠ 0` and `E ≠ 1`). -/
def HasNonTrivialLocalAlgebras : Prop :=
  ∀ o : K, ∃ E ∈ net.alg o, IsStarProjection E ∧ E ≠ 0 ∧ E ≠ 1

theorem hasNonTrivialLocalAlgebras_def :
    net.HasNonTrivialLocalAlgebras =
      (∀ o : K, ∃ E ∈ net.alg o, IsStarProjection E ∧ E ≠ 0 ∧ E ≠ 1) :=
  rfl

theorem hasNonTrivialLocalAlgebras_iff :
    net.HasNonTrivialLocalAlgebras ↔
      ∀ o : K, ∃ E ∈ net.alg o, IsStarProjection E ∧ E ≠ 0 ∧ E ≠ 1 :=
  Iff.rfl

/-- Given `o ⊂ a` and a nontrivial projection `E ∈ 𝒜(o)`, the Borchers property produces a
Cuntz pair of isometries `(w, v)` in `𝒜(a)`. -/
theorem exists_cuntz_pair_of_strictRel {o a : K} (hoa : CausalPoset.strictRel o a)
    {E : H →L[ℂ] H} (hEo : E ∈ net.alg o) (hEproj : IsStarProjection E)
    (hE0 : E ≠ 0) (hE1 : E ≠ 1) :
    ∃ w ∈ net.alg a, ∃ v ∈ net.alg a,
      star w * w = 1 ∧ star v * v = 1 ∧ w * star w + v * star v = 1 ∧
      star w * v = 0 ∧ star v * w = 0 := by
  have hE1_mem : 1 - E ∈ net.alg o := sub_mem (one_mem _) hEo
  have hE1_proj : IsStarProjection (1 - E) := hEproj.one_sub
  have hE1_ne : 1 - E ≠ 0 := sub_ne_zero.mpr (Ne.symm hE1)
  obtain ⟨w, hwa, hww, hwE⟩ := net.borchers hoa E hEo hEproj hE0
  obtain ⟨v, hva, hvv, hvE⟩ := net.borchers hoa (1 - E) hE1_mem hE1_proj hE1_ne
  have hsum : w * star w + v * star v = 1 := by
    rw [hwE, hvE, add_sub_cancel]
  have hwv : star w * v = 0 := by
    calc star w * v
      _ = (star w * w) * (star w * v) * (star v * v) := by rw [hww, hvv, one_mul, mul_one]
      _ = star w * ((w * star w) * (v * star v)) * v := by simp only [mul_assoc]
      _ = star w * (E * (1 - E)) * v := by rw [hwE, hvE]
      _ = 0 := by rw [hEproj.mul_one_sub_self, mul_zero, zero_mul]
  have hvw : star v * w = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hwv
  exact ⟨w, hwa, v, hva, hww, hvv, hsum, hwv, hvw⟩

/-- Under non-trivial local algebras and the Borchers property, every local algebra `𝒜(a)`
contains a Cuntz pair of isometries `(w, v)` with `w^* w = 1`, `v^* v = 1`,
`w w^* + v v^* = 1`, `w^* v = 0`, and `v^* w = 0`. -/
theorem exists_cuntz_pair_of_borchers (hnt : net.HasNonTrivialLocalAlgebras) (a : K) :
    ∃ w ∈ net.alg a, ∃ v ∈ net.alg a,
      star w * w = 1 ∧ star v * v = 1 ∧ w * star w + v * star v = 1 ∧
      star w * v = 0 ∧ star v * w = 0 := by
  obtain ⟨o, _, hoa, _⟩ := CausalPoset.k1 a
  obtain ⟨E, hEo, hEproj, hE0, hE1⟩ := hnt o
  exact net.exists_cuntz_pair_of_strictRel hoa hEo hEproj hE0 hE1

end CuntzPairs

end ObservableNet

end Papers.arxiv_2306_08449
