module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Richter, "Positive Harmonic Functions
   on Graphs with Nilpotent Group Actions", arXiv:2305.01354, https://arxiv.org/abs/2305.01354.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import «Papers».arxiv_2305_01354.ExtremePoints

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Free Lattice Actions and Perron–Frobenius Eigenvalue Bijection

This module formalizes the character-to-vector identification, the Perron–Frobenius matrices
`Q_α`, the ground state transform `H_h`, and `\label{rhobij}` from Section 3.2 of Matti Richter,
*Positive Harmonic Functions on Graphs with Nilpotent Group Actions*, `arXiv:2305.01354v1`, under
standard Lean axioms.

## Main declarations

* `stdLatticeGen`, `latticeInner`, `expLatticeChar`, `logLatticeChar`: identification of positive
  characters on `Multiplicative (Fin d → ℤ)` with `EuclideanSpace ℝ (Fin d)`.
* `isNilpotent_multiplicative_pi`, `exists_finset_isFundamentalDomain_mem`: nilpotency of `ℤ^d` and
  Finset fundamental domains containing `x₀`.
* `WeightedDigraph.rhoMap`, `WeightedDigraph.injective_rhoMap`: the map `ρ : ℳ_ℝ → ℝ^d` and its
  injectivity.
* `WeightedDigraph.groundStateOp`, `WeightedDigraph.groundStateOp_shiftOp`: ground state transform
  `H_h` and shift commutation.
* `WeightedDigraph.perronMatrix`, `WeightedDigraph.isIrreducible_perronMatrix`,
  `WeightedDigraph.exists_unique_perronEigenvector`, `WeightedDigraph.exists_inv_rhoMap_formula`,
  `WeightedDigraph.bijective_rhoMap`: Perron–Frobenius eigenvector representation and bijectivity of
  `ρ` (`Lemma rhobij`).

## Source correspondence

* Character correspondence and `Q_α` (`main.tex` lines 672–690): `latticeInner`, `expLatticeChar`,
  `logLatticeChar`, `WeightedDigraph.rhoMap`, `WeightedDigraph.perronMatrix`,
  `WeightedDigraph.isIrreducible_perronMatrix`.
* `\label{rhobij}` (`main.tex` lines 693–722): `WeightedDigraph.groundStateOp`,
  `WeightedDigraph.groundStateOp_shiftOp`, `WeightedDigraph.bijective_rhoMap`,
  `WeightedDigraph.exists_inv_rhoMap_formula`.
-/

public section

namespace Papers.arxiv_2305_01354

open Function Set
open scoped Topology Matrix

section FreeLatticePerronFrobenius

/-- `k`-th standard basis generator of `Multiplicative (Fin d → ℤ)` (`main.tex` line 673). -/
def stdLatticeGen {d : ℕ} (k : Fin d) : Multiplicative (Fin d → ℤ) :=
  Multiplicative.ofAdd (Pi.single k (1 : ℤ))

/-- Pairing `⟨α, z⟩ = ∑_{k=1}^d α_k z_k` between `α : EuclideanSpace ℝ (Fin d)` and
`z : Multiplicative (Fin d → ℤ)` (`main.tex` line 674). -/
def latticeInner {d : ℕ} (α : EuclideanSpace ℝ (Fin d))
    (z : Multiplicative (Fin d → ℤ)) : ℝ :=
  ∑ k : Fin d, α k * (Multiplicative.toAdd z k : ℝ)

@[simp]
theorem latticeInner_one {d : ℕ} (α : EuclideanSpace ℝ (Fin d)) :
    latticeInner α 1 = 0 := by
  simp [latticeInner]

@[simp]
theorem latticeInner_mul {d : ℕ} (α : EuclideanSpace ℝ (Fin d))
    (z₁ z₂ : Multiplicative (Fin d → ℤ)) :
    latticeInner α (z₁ * z₂) = latticeInner α z₁ + latticeInner α z₂ := by
  simp only [latticeInner, toAdd_mul, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

@[simp]
theorem latticeInner_inv {d : ℕ} (α : EuclideanSpace ℝ (Fin d))
    (z : Multiplicative (Fin d → ℤ)) :
    latticeInner α z⁻¹ = -latticeInner α z := by
  simp [latticeInner, mul_neg, Finset.sum_neg_distrib]

theorem latticeInner_add_left {d : ℕ} (α₁ α₂ : EuclideanSpace ℝ (Fin d))
    (z : Multiplicative (Fin d → ℤ)) :
    latticeInner (α₁ + α₂) z = latticeInner α₁ z + latticeInner α₂ z := by
  simp [latticeInner, add_mul, Finset.sum_add_distrib]

theorem latticeInner_smul_left {d : ℕ} (c : ℝ) (α : EuclideanSpace ℝ (Fin d))
    (z : Multiplicative (Fin d → ℤ)) :
    latticeInner (c • α) z = c * latticeInner α z := by
  simp [latticeInner, mul_assoc, Finset.mul_sum]

@[simp]
theorem latticeInner_stdLatticeGen {d : ℕ} (α : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    latticeInner α (stdLatticeGen k) = α k := by
  classical
  simp [latticeInner, stdLatticeGen, Pi.single_apply]

/-- Positive multiplicative character `z ↦ exp(⟨α, z⟩)` on `Multiplicative (Fin d → ℤ)` associated
to `α : EuclideanSpace ℝ (Fin d)` (`main.tex` lines 674, 678). -/
noncomputable def expLatticeChar {d : ℕ} (α : EuclideanSpace ℝ (Fin d)) :
    Multiplicative (Fin d → ℤ) →* ℝ where
  toFun z := Real.exp (latticeInner α z)
  map_one' := by simp
  map_mul' z₁ z₂ := by rw [latticeInner_mul, Real.exp_add]

@[simp]
theorem expLatticeChar_apply {d : ℕ} (α : EuclideanSpace ℝ (Fin d))
    (z : Multiplicative (Fin d → ℤ)) :
    expLatticeChar α z = Real.exp (latticeInner α z) := by rfl

theorem expLatticeChar_pos {d : ℕ} (α : EuclideanSpace ℝ (Fin d))
    (z : Multiplicative (Fin d → ℤ)) :
    0 < expLatticeChar α z :=
  Real.exp_pos _

/-- Vector `log ∘ γ ∈ ℝ^d` associated to a multiplicative character
`γ : Multiplicative (Fin d → ℤ) →* ℝ` (`main.tex` line 678). -/
noncomputable def logLatticeChar {d : ℕ} (γ : Multiplicative (Fin d → ℤ) →* ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm
    (fun k : Fin d ↦ Real.log (γ (stdLatticeGen k)))

@[simp]
theorem logLatticeChar_apply {d : ℕ} (γ : Multiplicative (Fin d → ℤ) →* ℝ) (k : Fin d) :
    logLatticeChar γ k = Real.log (γ (stdLatticeGen k)) := by rfl

@[simp]
theorem logLatticeChar_expLatticeChar {d : ℕ} (α : EuclideanSpace ℝ (Fin d)) :
    logLatticeChar (expLatticeChar α) = α := by
  ext k
  simp

theorem expLatticeChar_logLatticeChar {d : ℕ} {γ : Multiplicative (Fin d → ℤ) →* ℝ}
    (hγ : ∀ z, 0 < γ z) :
    expLatticeChar (logLatticeChar γ) = γ := by
  classical
  let ψ : (Fin d → ℤ) →+ ℝ :=
    { toFun := fun u ↦ Real.log (γ (Multiplicative.ofAdd u))
      map_zero' := by simp
      map_add' := fun u v ↦ by
        rw [ofAdd_add, map_mul, Real.log_mul (hγ _).ne' (hγ _).ne'] }
  apply MonoidHom.ext
  intro z
  have hu : Multiplicative.toAdd z =
      ∑ k : Fin d, (Multiplicative.toAdd z k) • Pi.single k (1 : ℤ) := by
    ext j
    simp [Pi.single_apply]
  have hψ : ψ (Multiplicative.toAdd z) = latticeInner (logLatticeChar γ) z := by
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddMonoidHom.map_zsmul, zsmul_eq_mul, mul_comm, logLatticeChar_apply]
    rfl
  rw [expLatticeChar_apply, ← hψ]
  exact Real.exp_log (hγ z)

/-- The free abelian lattice `Multiplicative (Fin d → ℤ)` is nilpotent. -/
theorem isNilpotent_multiplicative_pi (d : ℕ) :
    Group.IsNilpotent (Multiplicative (Fin d → ℤ)) := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨1, ?_⟩
  rw [Subgroup.top_lowerCentralSeries_one, eq_bot_iff, _root_.commutator_def,
    Subgroup.commutator_def, Subgroup.closure_le]
  rintro _ ⟨a, -, b, -, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_def]
  ext k
  change Multiplicative.toAdd a k + Multiplicative.toAdd b k +
      (-Multiplicative.toAdd a k) + (-Multiplicative.toAdd b k) = 0
  ring

/-- Extraction of a `Finset` fundamental domain containing `x₀` from a cocompact group action. -/
theorem exists_finset_isFundamentalDomain_mem {G X : Type*} [Group G] [MulAction G X]
    (hcocomp : IsCocompactAction G X) (x₀ : X) :
    ∃ V : Finset X, IsFundamentalDomain G (V : Set X) ∧ x₀ ∈ V := by
  classical
  obtain ⟨Vset, hVset, hx₀Vset⟩ := exists_isFundamentalDomain_mem hcocomp x₀
  have hV_fin : Vset.Finite := (isFundamentalDomain_def.mp hVset).1
  refine ⟨hV_fin.toFinset, ?_, hV_fin.mem_toFinset.mpr hx₀Vset⟩
  rwa [Set.Finite.coe_toFinset]

namespace WeightedDigraph

variable {X : Type*}

/-- Map `ρ : ℳ_ℝ → ℝ^d` sending a normalized positive multiplicative eigenfunction `f ∈ ℳ_ℝ` to
`k ↦ log(γ_f(e_k)) = log(f(e_k • x₀))` (`main.tex` lines 678, 872). -/
noncomputable def rhoMap (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (x₀ : X)
    (f : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm
    (fun k : Fin d ↦ Real.log (f.1 (stdLatticeGen k • x₀)))

@[simp]
theorem rhoMap_apply (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (x₀ : X)
    (f : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ)
    (k : Fin d) :
    W.rhoMap d x₀ f k = Real.log (f.1 (stdLatticeGen k • x₀)) := by rfl

theorem rhoMap_eq_logLatticeChar {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) {x₀ : X}
    (f : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ)
    {γ : Multiplicative (Fin d → ℤ) →* ℝ}
    (hγ : IsMultiplicative (G := Multiplicative (Fin d → ℤ)) f.1 γ) :
    W.rhoMap d x₀ f = logLatticeChar γ := by
  rcases (W.mem_multNormPosHarmonicClosureUnion_iff _ x₀ Set.univ).mp f.2 with ⟨l, -, hfl⟩
  rw [W.multNormPosHarmonicClosureLambda_def (Multiplicative (Fin d → ℤ)),
    (W.subPotential l).mem_multNormPosHarmonicClosure_iff (Multiplicative (Fin d → ℤ)) x₀] at hfl
  have hx₀ : f.1 x₀ = 1 :=
    (((W.subPotential l).mem_posSuperharmonicSetOne_iff x₀).mp
      ((W.subPotential l).normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hfl.1)).2
  have hm := (isMultiplicative_iff_eval f.1 γ).mp hγ
  ext k
  simp [hm.2 (stdLatticeGen k) x₀, hx₀]

theorem isMultiplicative_expLatticeChar_rhoMap {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X] (W : WeightedDigraph X) {x₀ : X}
    (f : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ) :
    IsMultiplicative (G := Multiplicative (Fin d → ℤ)) f.1
      (expLatticeChar (W.rhoMap d x₀ f)) := by
  rcases (W.mem_multNormPosHarmonicClosureUnion_iff _ x₀ Set.univ).mp f.2 with ⟨l, -, hfl⟩
  rw [W.multNormPosHarmonicClosureLambda_def (Multiplicative (Fin d → ℤ)),
    (W.subPotential l).mem_multNormPosHarmonicClosure_iff (Multiplicative (Fin d → ℤ)) x₀] at hfl
  rcases hfl with ⟨_, γ, hγ⟩
  rw [W.rhoMap_eq_logLatticeChar f hγ,
    expLatticeChar_logLatticeChar ((isMultiplicative_def f.1 γ).mp hγ).1]
  exact hγ

/-- Injectivity of `ρ : ℳ_ℝ → ℝ^d` (`main.tex` line 680, deduced from `Lemma supersubharm`). -/
theorem injective_rhoMap {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X) (x₀ : X) :
    Function.Injective (W.rhoMap d x₀) := by
  intro f₁ f₂ hρ
  rcases (W.mem_multNormPosHarmonicClosureUnion_iff _ x₀ Set.univ).mp f₁.2 with ⟨l₁, -, hf₁⟩
  rcases (W.mem_multNormPosHarmonicClosureUnion_iff _ x₀ Set.univ).mp f₂.2 with ⟨l₂, -, hf₂⟩
  rw [W.multNormPosHarmonicClosureLambda_def (Multiplicative (Fin d → ℤ)),
    (W.subPotential l₁).mem_multNormPosHarmonicClosure_iff (Multiplicative (Fin d → ℤ)) x₀] at hf₁
  rw [W.multNormPosHarmonicClosureLambda_def (Multiplicative (Fin d → ℤ)),
    (W.subPotential l₂).mem_multNormPosHarmonicClosure_iff (Multiplicative (Fin d → ℤ)) x₀] at hf₂
  have hLF₁ : (W.subPotential l₁).IsLocallyFinite := (W.isLocallyFinite_subPotential l₁).mpr hLF
  have hLF₂ : (W.subPotential l₂).IsLocallyFinite := (W.isLocallyFinite_subPotential l₂).mpr hLF
  have hconn₁ : (W.subPotential l₁).IsConnected := (W.isConnected_subPotential l₁).mpr hconn
  have hconn₂ : (W.subPotential l₂).IsConnected := (W.isConnected_subPotential l₂).mpr hconn
  have hh₁ := (W.subPotential l₁).mem_harmonicSet_of_mem_normPosHarmonicClosure_of_isLocallyFinite
    hLF₁ hf₁.1
  have hh₂ := (W.subPotential l₂).mem_harmonicSet_of_mem_normPosHarmonicClosure_of_isLocallyFinite
    hLF₂ hf₂.1
  have hs₁ := ((W.subPotential l₁).mem_posSuperharmonicSetOne_iff x₀).mp
    ((W.subPotential l₁).normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hf₁.1)
  have hs₂ := ((W.subPotential l₂).mem_posSuperharmonicSetOne_iff x₀).mp
    ((W.subPotential l₂).normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hf₂.1)
  have hpos₁ := (W.subPotential l₁).pos_of_mem_posSuperharmonicSet hconn₁ hs₁.1
  have hpos₂ := (W.subPotential l₂).pos_of_mem_posSuperharmonicSet hconn₂ hs₂.1
  have hm₁ := W.isMultiplicative_expLatticeChar_rhoMap f₁
  have hm₂ := hρ ▸ W.isMultiplicative_expLatticeChar_rhoMap f₂
  apply Subtype.ext
  rcases le_total l₂ l₁ with hle | hle
  · have hsub₂ : (W.subPotential l₁).IsSubharmonic f₂.1 := by
      rw [(W.subPotential l₁).isSubharmonic_iff]
      refine ⟨(W.subPotential l₁).mem_schrodingerDom_of_isLocallyFinite hLF₁ f₂.1, fun x ↦ ?_⟩
      have heq₂ : W.schrodingerOp f₂.1 x - l₂ * f₂.1 x = 0 := by
        have h := ((W.subPotential l₂).mem_harmonicSet_iff.mp hh₂).2 x
        rwa [W.schrodingerOp_subPotential, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [W.schrodingerOp_subPotential, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hpos₂ x]
    exact ((W.subPotential l₁).eq_and_mem_harmonicSet_of_superharmonic_of_isSubharmonic
      hconn₁ hcocomp hpos₁ hpos₂ hs₁.2 hs₂.2 hm₁ hm₂
      ((W.subPotential l₁).harmonicSet_subset_superharmonicSet hh₁) hsub₂).1
  · have hsub₁ : (W.subPotential l₂).IsSubharmonic f₁.1 := by
      rw [(W.subPotential l₂).isSubharmonic_iff]
      refine ⟨(W.subPotential l₂).mem_schrodingerDom_of_isLocallyFinite hLF₂ f₁.1, fun x ↦ ?_⟩
      have heq₁ : W.schrodingerOp f₁.1 x - l₁ * f₁.1 x = 0 := by
        have h := ((W.subPotential l₁).mem_harmonicSet_iff.mp hh₁).2 x
        rwa [W.schrodingerOp_subPotential, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [W.schrodingerOp_subPotential, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hpos₁ x]
    exact (((W.subPotential l₂).eq_and_mem_harmonicSet_of_superharmonic_of_isSubharmonic
      hconn₂ hcocomp hpos₂ hpos₁ hs₂.2 hs₁.2 hm₂ hm₁
      ((W.subPotential l₂).harmonicSet_subset_superharmonicSet hh₂) hsub₁).1).symm

/-- Ground state transform `H_h f(x) = (h x)⁻¹ * H(h * f)(x)` of `H_{b, c}` with respect to a
positive function `h : X → ℝ` (`main.tex` line 701). -/
noncomputable def groundStateOp (W : WeightedDigraph X) (h f : X → ℝ) (x : X) : ℝ :=
  (h x)⁻¹ * W.schrodingerOp (fun y ↦ h y * f y) x

/-- Commutation `H_h (T_g f) = T_g (H_h f)` of the ground state transform with group shifts when
`h` is strictly positive and `G`-multiplicative and `H` is `G`-invariant (`main.tex` lines
702–707). -/
theorem groundStateOp_shiftOp {G : Type*} [Group G] [MulAction G X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hG : W.IsOpInvariant (⊤ : Subgroup G))
    {h : X → ℝ} {γ : G →* ℝ} (hh_pos : ∀ x, 0 < h x) (hh_mult : IsMultiplicative (G := G) h γ)
    (g : G) (f : X → ℝ) :
    W.groundStateOp h (shiftOp (G := G) g f) =
      shiftOp (G := G) g (W.groundStateOp h f) := by
  have hm := (isMultiplicative_iff_eval h γ).mp hh_mult
  have hprod_eq : (fun y ↦ h y * shiftOp (G := G) g f y) =
      (γ g) • shiftOp (G := G) g (fun y ↦ h y * f y) := by
    ext y
    simp only [shiftOp_apply, Pi.smul_apply, smul_eq_mul]
    have hy : h y = γ g * h (g⁻¹ • y) := by simpa using hm.2 g (g⁻¹ • y)
    rw [hy]
    ring
  ext x
  rw [groundStateOp, hprod_eq, W.schrodingerOp_smul,
    ((W.isOpInvariant_def ⊤).mp hG g (Subgroup.mem_top g)).2 _
      (W.mem_schrodingerDom_of_isLocallyFinite hLF _)]
  simp only [Pi.smul_apply, smul_eq_mul, shiftOp_apply, groundStateOp]
  have hx : h x = γ g * h (g⁻¹ • x) := by simpa using hm.2 g (g⁻¹ • x)
  have hγ_ne : γ g ≠ 0 := (hm.1 g).ne'
  have hh_ne : h (g⁻¹ • x) ≠ 0 := (hh_pos (g⁻¹ • x)).ne'
  rw [hx]
  field_simp [hγ_ne, hh_ne]

/-- Perron–Frobenius matrix `Q_α` indexed by a nonempty finite fundamental domain `V` (`main.tex`
lines 684–686). -/
noncomputable def perronMatrix (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (V : Finset X) (hV_ne : V.Nonempty)
    (α : EuclideanSpace ℝ (Fin d)) : Matrix V V ℝ :=
  fun v w ↦
    (∑' z : Multiplicative (Fin d → ℤ), W.b v.1 (z • w.1) * Real.exp (latticeInner α z)) +
      (by classical exact if v = w then V.sup' hV_ne W.deg - W.deg v.1 else 0)

private lemma summable_perronMatrix_term {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite)
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (α : EuclideanSpace ℝ (Fin d)) (x y : X) :
    Summable
      (fun z : Multiplicative (Fin d → ℤ) ↦ W.b x (z • y) * Real.exp (latticeInner α z)) := by
  have hinj : Function.Injective (fun z : Multiplicative (Fin d → ℤ) ↦ z • y) := by
    intro z₁ z₂ heq
    dsimp only at heq
    have hz : (z₂⁻¹ * z₁) • y = y := by rw [mul_smul, heq, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfree _ y hz)).symm
  have hfin : {z : Multiplicative (Fin d → ℤ) | 0 < W.b x (z • y)}.Finite :=
    ((W.isLocallyFinite_def.mp hLF) x).preimage hinj.injOn
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun z hz ↦ ?_
  have hnot : ¬ 0 < W.b x (z • y) := by simpa [hfin] using hz
  have hb0 : W.b x (z • y) = 0 := le_antisymm (le_of_not_gt hnot) (W.b_nonneg x (z • y))
  simp [hb0]

theorem perronMatrix_nonneg {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (V : Finset X) (hV_ne : V.Nonempty)
    (α : EuclideanSpace ℝ (Fin d)) (v w : V) :
    0 ≤ W.perronMatrix d V hV_ne α v w := by
  unfold perronMatrix
  refine add_nonneg
    (tsum_nonneg fun z ↦ mul_nonneg (W.b_nonneg _ _) (Real.exp_nonneg _)) ?_
  classical
  split_ifs with hvw
  · exact sub_nonneg.mpr (Finset.le_sup' W.deg v.2)
  · exact le_rfl

private lemma pow_nonneg_of_entry_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (k : ℕ) (i j : ι), 0 ≤ (A ^ k) i j
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (pow_nonneg_of_entry_nonneg hA k i m) (hA m j)

private lemma transGen_of_reflTransGen_step_reflTransGen {R : X → X → Prop}
    {a b c d : X} (hab : Relation.ReflTransGen R a b) (hbc : R b c)
    (hcd : Relation.ReflTransGen R c d) :
    Relation.TransGen R a d := by
  have hac : Relation.TransGen R a c := by
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.TransGen.single hbc
    | @head u v huv _ ih => exact Relation.TransGen.head huv ih
  induction hcd with
  | refl => exact hac
  | @tail u v _ huv ih => exact Relation.TransGen.tail ih huv

/-- Irreducibility of `Q_α` (`main.tex` lines 687–690) whenever the connected graph has at least
one positive-weight edge (in particular whenever `[Nontrivial X]`). -/
theorem isIrreducible_perronMatrix {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    {V : Finset X} (hV : IsFundamentalDomain (Multiplicative (Fin d → ℤ)) (V : Set X))
    (hV_ne : V.Nonempty) (hedge : ∃ x y : X, 0 < W.b x y)
    (α : EuclideanSpace ℝ (Fin d)) :
    (W.perronMatrix d V hV_ne α).IsIrreducible := by
  classical
  let Q := W.perronMatrix d V hV_ne α
  have hQ_nn : ∀ v w : V, 0 ≤ Q v w := W.perronMatrix_nonneg V hV_ne α
  have hsingle : ∀ (z₁ z₂ : Multiplicative (Fin d → ℤ)) (w₁ w₂ : V),
      0 < W.b (z₁ • w₁.1) (z₂ • w₂.1) → 0 < Q w₁ w₂ := by
    intro z₁ z₂ w₁ w₂ hb
    have hb' : 0 < W.b w₁.1 ((z₁⁻¹ * z₂) • w₂.1) := by
      have hinv := ((W.isGraphInvariant_def ⊤).mp hW z₁⁻¹ (Subgroup.mem_top _)
        (z₁ • w₁.1) (z₂ • w₂.1)).1
      rw [← hinv, inv_smul_smul, ← mul_smul] at hb
      exact hb
    have hterm_pos :
        0 < W.b w₁.1 ((z₁⁻¹ * z₂) • w₂.1) * Real.exp (latticeInner α (z₁⁻¹ * z₂)) :=
      mul_pos hb' (Real.exp_pos _)
    have hsum_ge :
        W.b w₁.1 ((z₁⁻¹ * z₂) • w₂.1) * Real.exp (latticeInner α (z₁⁻¹ * z₂)) ≤
          ∑' z, W.b w₁.1 (z • w₂.1) * Real.exp (latticeInner α z) :=
      (W.summable_perronMatrix_term hLF hfree α w₁.1 w₂.1).le_tsum (z₁⁻¹ * z₂)
        fun z _ ↦ mul_nonneg (W.b_nonneg _ _) (Real.exp_nonneg _)
    have hdiag_nn : 0 ≤ (if w₁ = w₂ then V.sup' hV_ne W.deg - W.deg w₁.1 else 0) := by
      split_ifs
      · exact sub_nonneg.mpr (Finset.le_sup' W.deg w₁.2)
      · exact le_rfl
    dsimp only [Q, perronMatrix]
    linarith
  have htrans_pow : ∀ {a c : X}, Relation.TransGen (fun x y ↦ 0 < W.b x y) a c →
      ∀ (z₁ z₂ : Multiplicative (Fin d → ℤ)) (w₁ w₂ : V),
        z₁ • w₁.1 = a → z₂ • w₂.1 = c → ∃ k > 0, 0 < (Q ^ k) w₁ w₂ := by
    intro a c htr
    induction htr with
    | single hac =>
      intro z₁ z₂ w₁ w₂ ha hc
      subst ha hc
      refine ⟨1, zero_lt_one, ?_⟩
      rw [pow_one]
      exact hsingle z₁ z₂ w₁ w₂ hac
    | @tail m c _ hmc ih =>
      intro z₁ z₂ w₁ w₂ ha hc
      obtain ⟨zm, vm, hvmV, hzm⟩ := hV.exists_smul_eq m
      let wm : V := ⟨vm, hvmV⟩
      obtain ⟨k, hk_pos, hQk⟩ := ih z₁ zm w₁ wm ha hzm
      have hQ1 : 0 < Q wm w₂ := hsingle zm z₂ wm w₂ (by rwa [hzm, hc])
      refine ⟨k + 1, Nat.succ_pos k, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      have hterm : 0 < (Q ^ k) w₁ wm * Q wm w₂ := mul_pos hQk hQ1
      have hle : (Q ^ k) w₁ wm * Q wm w₂ ≤ ∑ u : V, (Q ^ k) w₁ u * Q u w₂ :=
        Finset.single_le_sum
          (fun u _ ↦ mul_nonneg (pow_nonneg_of_entry_nonneg hQ_nn k w₁ u) (hQ_nn u w₂))
          (Finset.mem_univ wm)
      exact hterm.trans_le hle
  rw [Matrix.isIrreducible_iff_exists_pow_pos hQ_nn]
  intro v w
  obtain ⟨x₁, y₁, hxy₁⟩ := hedge
  have hvw := transGen_of_reflTransGen_step_reflTransGen
    ((W.isConnected_def.mp hconn) v.1 x₁) hxy₁ ((W.isConnected_def.mp hconn) y₁ w.1)
  exact htrans_pow hvw 1 1 v w (one_smul _ _) (one_smul _ _)

/-- Existence and uniqueness of the positive eigenvector `φ_α : V → ℝ` of `Q_α` normalized by
`φ_α ⟨x₀, hx₀V⟩ = 1` with eigenvalue `Matrix.perronRoot Q_α` (`main.tex` lines 691, 714–716). -/
theorem exists_unique_perronEigenvector {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    {V : Finset X} (hV : IsFundamentalDomain (Multiplicative (Fin d → ℤ)) (V : Set X))
    {x₀ : X} (hx₀V : x₀ ∈ V) (α : EuclideanSpace ℝ (Fin d)) :
    let hV_ne : V.Nonempty := ⟨x₀, hx₀V⟩
    let Q := W.perronMatrix d V hV_ne α
    ∃! φ : V → ℝ, (∀ v : V, 0 < φ v) ∧ φ ⟨x₀, hx₀V⟩ = 1 ∧
      Q *ᵥ φ = Matrix.perronRoot Q • φ := by
  classical
  intro hV_ne Q
  have : Nonempty V := ⟨⟨x₀, hx₀V⟩⟩
  by_cases hedge : ∃ x y : X, 0 < W.b x y
  · have hQ_irr : Q.IsIrreducible :=
      W.isIrreducible_perronMatrix hLF hconn hW hfree hV hV_ne hedge α
    obtain ⟨r, hr_pos, u, hu_pos, hQu⟩ := hQ_irr.exists_mulVec_eq_smul
    have hroot : Matrix.perronRoot Q = r :=
      Matrix.perronRoot_eq_of_isIrreducible_mulVec hQ_irr hr_pos.le hu_pos hQu
    let v₀ : V := ⟨x₀, hx₀V⟩
    let φ : V → ℝ := (u v₀)⁻¹ • u
    have hφ_pos : ∀ v : V, 0 < φ v := fun v ↦ mul_pos (inv_pos.mpr (hu_pos v₀)) (hu_pos v)
    have hφ_norm : φ v₀ = 1 := inv_mul_cancel₀ (hu_pos v₀).ne'
    have hQφ : Q *ᵥ φ = Matrix.perronRoot Q • φ := by
      dsimp only [φ]
      rw [Matrix.mulVec_smul, hQu, hroot, smul_comm]
    refine ⟨φ, ⟨hφ_pos, hφ_norm, hQφ⟩, ?_⟩
    rintro ψ ⟨hψ_pos, hψ_norm, hQψ⟩
    have hψ_nn : 0 ≤ ψ := fun v ↦ (hψ_pos v).le
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
      have : ψ v₀ = 0 := congrFun h0 v₀
      linarith
    obtain ⟨c, _, hc⟩ :=
      hQ_irr.exists_pos_eq_smul_of_mulVec_eq_smul hφ_pos hQφ hψ_nn hψ_ne hQψ
    have hc1 : c = 1 := by
      have hv := congrFun hc v₀
      rw [Pi.smul_apply, smul_eq_mul, hψ_norm, hφ_norm, mul_one] at hv
      exact hv.symm
    rw [hc, hc1, one_smul]
  · have hedge' : ∀ x y : X, W.b x y ≤ 0 :=
      fun x y ↦ le_of_not_gt fun h ↦ hedge ⟨x, y, h⟩
    have hb0 : ∀ x y : X, W.b x y = 0 :=
      fun x y ↦ le_antisymm (hedge' x y) (W.b_nonneg x y)
    have hsubX : ∀ x : X, x = x₀ := by
      intro x
      have hx := (W.isConnected_def.mp hconn) x₀ x
      induction hx with
      | refl => rfl
      | @tail u v _ huv _ =>
        rw [hb0 u v] at huv
        exact False.elim (lt_irrefl 0 huv)
    have hsubV : Subsingleton V := ⟨fun v w ↦ Subtype.ext ((hsubX v.1).trans (hsubX w.1).symm)⟩
    have hQ0 : Q = 0 := by
      ext v w
      dsimp only [Q, perronMatrix]
      have hdeg_eq : V.sup' hV_ne W.deg = W.deg v.1 := by
        refine le_antisymm (Finset.sup'_le hV_ne _ fun u _ ↦ ?_) (Finset.le_sup' W.deg v.2)
        rw [hsubX u, hsubX v.1]
      simp [hb0, hdeg_eq]
    have hroot0 : Matrix.perronRoot (0 : Matrix V V ℝ) = 0 := by
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (Matrix.perronRoot_nonneg 0)
      rw [zero_add]
      have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt (A := (0 : Matrix V V ℝ))
        (fun _ _ ↦ le_rfl) zero_lt_one (M := ε) (fun _ ↦ by simp [hε])
      simpa using hlt
    refine ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, rfl, ?_⟩, ?_⟩
    · rw [hQ0, hroot0, zero_smul, Matrix.zero_mulVec]
    rintro ψ ⟨_, hψ_norm, _⟩
    ext v
    have hv : v = ⟨x₀, hx₀V⟩ := Subsingleton.elim v ⟨x₀, hx₀V⟩
    rw [hv, hψ_norm]

/-- **`Lemma rhobij`** (`main.tex` lines 693–722): for a locally finite connected graph `(b, c)`
with a free cocompact `ℤ^d`-action leaving `(b, c)` invariant and a finite fundamental domain `V`
containing `x₀`, the map `ρ : ℳ_ℝ → ℝ^d` is bijective, and for every `α ∈ ℝ^d` its preimage
`f = ρ⁻¹(α)` satisfies `f(z • v) = exp(⟨α, z⟩) * φ_α(v)` and `f ∈ ℳ_λ` for
`λ = max_{v ∈ V} deg(v) - θ(α)`, where `θ(α) = Matrix.perronRoot Q_α` and `φ_α` is the unique
normalized positive Perron–Frobenius eigenvector of `Q_α`. -/
theorem exists_inv_rhoMap_formula {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    {V : Finset X} (hV : IsFundamentalDomain (Multiplicative (Fin d → ℤ)) (V : Set X))
    {x₀ : X} (hx₀V : x₀ ∈ V) (α : EuclideanSpace ℝ (Fin d)) :
    let hV_ne : V.Nonempty := ⟨x₀, hx₀V⟩
    let Q := W.perronMatrix d V hV_ne α
    let l := V.sup' hV_ne W.deg - Matrix.perronRoot Q
    ∃ (φ : V → ℝ)
      (f : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ),
      (∀ v : V, 0 < φ v) ∧ φ ⟨x₀, hx₀V⟩ = 1 ∧ Q *ᵥ φ = Matrix.perronRoot Q • φ ∧
      W.rhoMap d x₀ f = α ∧
      f.1 ∈ W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) x₀ l ∧
      ∀ (z : Multiplicative (Fin d → ℤ)) (v : V),
        f.1 (z • v.1) = Real.exp (latticeInner α z) * φ v := by
  classical
  intro hV_ne Q l
  obtain ⟨φ, ⟨hφ_pos, hφ_norm, hQφ⟩, _⟩ :=
    W.exists_unique_perronEigenvector hLF hconn hW hfree hV hx₀V α
  let e : V × Multiplicative (Fin d → ℤ) ≃ X :=
    Equiv.ofBijective (fun p ↦ p.2 • p.1.1)
      ⟨fun p₁ p₂ heq ↦ by
        have h := (hV.smul_eq_iff_of_free hfree p₁.1.2 p₂.1.2).mp heq
        exact Prod.ext (Subtype.ext h.2) h.1,
       fun x ↦ by
        obtain ⟨z, v, hvV, hzv⟩ := hV.exists_smul_eq x
        exact ⟨(⟨v, hvV⟩, z), hzv⟩⟩
  let fn : X → ℝ := fun x ↦ Real.exp (latticeInner α (e.symm x).2) * φ (e.symm x).1
  have hfn_smul : ∀ (z : Multiplicative (Fin d → ℤ)) (v : V),
      fn (z • v.1) = Real.exp (latticeInner α z) * φ v := by
    intro z v
    have he : e.symm (z • v.1) = (v, z) := e.symm_apply_apply (v, z)
    simp [fn, he]
  have hfn_pos : ∀ x : X, 0 < fn x := by
    intro x
    obtain ⟨z, v, hvV, rfl⟩ := hV.exists_smul_eq x
    rw [hfn_smul z ⟨v, hvV⟩]
    exact mul_pos (Real.exp_pos _) (hφ_pos ⟨v, hvV⟩)
  have hfn_x₀ : fn x₀ = 1 := by
    simpa [hφ_norm] using hfn_smul 1 ⟨x₀, hx₀V⟩
  have hfn_mult : IsMultiplicative (G := Multiplicative (Fin d → ℤ)) fn (expLatticeChar α) := by
    rw [isMultiplicative_iff_eval]
    refine ⟨expLatticeChar_pos α, fun g x ↦ ?_⟩
    obtain ⟨z, v, hvV, rfl⟩ := hV.exists_smul_eq x
    rw [← mul_smul, hfn_smul (g * z) ⟨v, hvV⟩, hfn_smul z ⟨v, hvV⟩, expLatticeChar_apply,
      latticeInner_mul, Real.exp_add, mul_assoc]
  have hW_l : (W.subPotential l).IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))) := by
    rw [(W.subPotential l).isGraphInvariant_def]
    intro g hg x y
    have h := (W.isGraphInvariant_def ⊤).mp hW g hg x y
    rw [W.subPotential_b, W.subPotential_c]
    exact ⟨h.1, by simp [h.2]⟩
  have hOp_l : (W.subPotential l).IsOpInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))) :=
    (W.subPotential l).isOpInvariant_of_isGraphInvariant hW_l
  have hLF_l : (W.subPotential l).IsLocallyFinite := (W.isLocallyFinite_subPotential l).mpr hLF
  have hfn_dom : fn ∈ (W.subPotential l).schrodingerDom :=
    (W.subPotential l).mem_schrodingerDom_of_isLocallyFinite hLF_l fn
  have hfn_harm_V : ∀ v : V, (W.subPotential l).schrodingerOp fn v.1 = 0 := by
    intro v
    rw [(W.subPotential l).schrodingerOp_eq_deg_mul_sub_tsum hfn_dom v.1, W.deg_subPotential]
    have hfv : fn v.1 = φ v := by simpa using hfn_smul 1 v
    have htsum_eq : (∑' y : X, (W.subPotential l).b v.1 y * fn y) =
        ∑ w : V, (∑' z : Multiplicative (Fin d → ℤ),
          W.b v.1 (z • w.1) * Real.exp (latticeInner α z)) * φ w := by
      rw [W.subPotential_b, ← e.tsum_eq]
      have hsum_prod : Summable (fun p : V × Multiplicative (Fin d → ℤ) ↦
          W.b v.1 (e p) * fn (e p)) :=
        e.summable_iff.mpr (W.summable_b_mul_of_mem_schrodingerDom
          ((W.schrodingerDom_subPotential l) ▸ hfn_dom) v.1)
      rw [hsum_prod.tsum_prod' (fun w ↦ by
        have hfun : (fun z : Multiplicative (Fin d → ℤ) ↦ W.b v.1 (e (w, z)) * fn (e (w, z))) =
            fun z ↦ (W.b v.1 (z • w.1) * Real.exp (latticeInner α z)) * φ w := by
          ext z
          change W.b v.1 (z • w.1) * fn (z • w.1) = _
          rw [hfn_smul z w, mul_assoc]
        rw [hfun]
        exact (W.summable_perronMatrix_term hLF hfree α v.1 w.1).mul_right (φ w)), tsum_fintype]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hfun : (fun z : Multiplicative (Fin d → ℤ) ↦ W.b v.1 (e (w, z)) * fn (e (w, z))) =
          fun z ↦ (W.b v.1 (z • w.1) * Real.exp (latticeInner α z)) * φ w := by
        ext z
        change W.b v.1 (z • w.1) * fn (z • w.1) = _
        rw [hfn_smul z w, mul_assoc]
      rw [hfun, tsum_mul_right]
    have hQφ_v : (Q *ᵥ φ) v = Matrix.perronRoot Q * φ v := by
      simpa using congrFun hQφ v
    have hQφ_expand : (Q *ᵥ φ) v =
        (∑ w : V, (∑' z : Multiplicative (Fin d → ℤ),
          W.b v.1 (z • w.1) * Real.exp (latticeInner α z)) * φ w) +
          (V.sup' hV_ne W.deg - W.deg v.1) * φ v := by
      rw [Matrix.mulVec, dotProduct]
      have hsplit : ∀ w : V, Q v w * φ w =
          (∑' z : Multiplicative (Fin d → ℤ),
            W.b v.1 (z • w.1) * Real.exp (latticeInner α z)) * φ w +
            (if w = v then (V.sup' hV_ne W.deg - W.deg v.1) * φ v else 0) := by
        intro w
        dsimp only [Q, perronMatrix]
        by_cases hwv : w = v
        · subst hwv
          simp [add_mul]
        · have hvw : v ≠ w := Ne.symm hwv
          simp [hwv, hvw]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ v]
      simp
    rw [hfv, htsum_eq]
    dsimp only [l]
    linarith [hQφ_v, hQφ_expand]
  have hfn_harm : fn ∈ (W.subPotential l).harmonicSet := by
    rw [(W.subPotential l).mem_harmonicSet_iff]
    refine ⟨hfn_dom, fun x ↦ ?_⟩
    obtain ⟨z, v, hvV, rfl⟩ := hV.exists_smul_eq x
    have hshift : shiftOp (G := Multiplicative (Fin d → ℤ)) z⁻¹ fn =
        (expLatticeChar α z) • fn := by
      have hm := (isMultiplicative_def fn (expLatticeChar α)).mp hfn_mult
      simpa using hm.2 z⁻¹
    have hop := congrFun (((W.subPotential l).isOpInvariant_def ⊤).mp hOp_l z⁻¹
      (Subgroup.mem_top _) |>.2 fn hfn_dom) v
    rw [hshift, (W.subPotential l).schrodingerOp_smul, Pi.smul_apply, smul_eq_mul,
      hfn_harm_V ⟨v, hvV⟩, mul_zero, shiftOp_inv_apply] at hop
    exact hop.symm
  have hfn_posHarmOne : fn ∈ (W.subPotential l).posHarmonicSetOne x₀ :=
    ((W.subPotential l).mem_posHarmonicSetOne_iff x₀).mpr
      ⟨((W.subPotential l).mem_posHarmonicSet_iff).mpr
        ⟨hfn_harm, fun x ↦ (hfn_pos x).le, ⟨x₀, hfn_pos x₀⟩⟩, hfn_x₀⟩
  have hfn_Ml : fn ∈ W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) x₀ l := by
    rw [W.multNormPosHarmonicClosureLambda_def (Multiplicative (Fin d → ℤ)),
      (W.subPotential l).mem_multNormPosHarmonicClosure_iff (Multiplicative (Fin d → ℤ)) x₀]
    exact ⟨(W.subPotential l).subset_normPosHarmonicClosure x₀ hfn_posHarmOne,
      ⟨expLatticeChar α, hfn_mult⟩⟩
  have hfn_union : fn ∈
      W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ :=
    (W.mem_multNormPosHarmonicClosureUnion_iff _ x₀ Set.univ).mpr ⟨l, trivial, hfn_Ml⟩
  let f_sub : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ :=
    ⟨fn, hfn_union⟩
  have hρ_eq : W.rhoMap d x₀ f_sub = α := by
    rw [W.rhoMap_eq_logLatticeChar f_sub hfn_mult, logLatticeChar_expLatticeChar]
  exact ⟨φ, f_sub, hφ_pos, hφ_norm, hQφ, hρ_eq, hfn_Ml, hfn_smul⟩

/-- **`Lemma rhobij` (bijectivity)**: under a free cocompact `ℤ^d`-action leaving a locally finite
connected graph `(b, c)` invariant, `ρ : ℳ_ℝ → ℝ^d` is bijective (`main.tex` line 694). -/
theorem bijective_rhoMap {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1) (x₀ : X) :
    Function.Bijective (W.rhoMap d x₀) := by
  refine ⟨W.injective_rhoMap hLF hconn hcocomp x₀, fun α ↦ ?_⟩
  obtain ⟨V, hV, hx₀V⟩ := exists_finset_isFundamentalDomain_mem hcocomp x₀
  obtain ⟨_, f, -, -, -, hρ, -, -⟩ :=
    W.exists_inv_rhoMap_formula hLF hconn hW hfree hV hx₀V α
  exact ⟨f, hρ⟩

end WeightedDigraph

end FreeLatticePerronFrobenius

end Papers.arxiv_2305_01354
