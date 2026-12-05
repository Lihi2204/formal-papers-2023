module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Algebra.Support

/-!
# Definitions for Limiting Problems of Fractional $p$-Laplacian Eigenvalue Systems

Shared canonical definitions and `@[simp]` API for the formalization of
H. Bueno and A. H. S. Medeiros, *On the limiting problems for two eigenvalue systems and
variations* (`arXiv:2304.00315`).

## Main declarations

- `Rn`: canonical Euclidean ambient space `EuclideanSpace ℝ (Fin N)`.
- `distBoundary`, `inradius`: distance to $\mathbb{R}^N \setminus \Omega$ and inradius $R$.
- `gagliardo`, `gagliardoReal`: canonical Gagliardo seminorm $[u]_{r,p}$ via
  `MeasureTheory.gagliardoSeminorm`.
- `MemW0sp`, `MemWsp`, `MemC0`, `MemC0Holder`, `supNorm`, `holderSeminorm`: fractional Sobolev
  and Hölder function spaces on a bounded open domain $\Omega \subset \mathbb{R}^N$.
- `IsExponentPair`: standing assumptions $(h_1)$ and $(h_2)$ on $\alpha, \beta$ and $\theta$.
- `Qstp`, `Lambda1`, `Lambda1Inf`, `Fp`, `FInf`, `fracPLapPairing`, `IsWeakSolP1`: Rayleigh
  quotient, principal eigenvalue, $\Gamma$-convergence functionals, and weak solutions for
  $(P_p^1)$.
- `fracPLapPointwise`, `LSp`, `LInfPlusLiteral`, `LInfMinusLiteral`, `LInfLiteral`, `LInfPlus`,
  `LInfMinus`, `LInf`, `IsViscSupersol`, `IsViscSubsol`, `IsViscSol`: pointwise fractional
  $p$-Laplacian, Hölder $\infty$-Laplacian operators (both literal and sign-consistent
  Lindgren–Lindqvist conventions), and viscosity solutions.
- `Qstp2`, `Lambda1_2`, `Lambda1Inf_2`, `Fp2`, `FInf2`, `IsWeakSolP2`: counterparts for $(P_p^2)$.
- `QstpVar`, `Lambda1Var`, `Lambda1InfVar`: counterparts for the maximum-point variation
  $(P_\infty^1)$ in Remark 7.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

/-- Canonical Euclidean ambient space $\mathbb{R}^N$. -/
public abbrev Rn (N : ℕ) := EuclideanSpace ℝ (Fin N)

public section

variable {N : ℕ}

/-! ### Domain Geometry and Function Spaces -/

/-- Distance from a point $x \in \mathbb{R}^N$ to the complement $\mathbb{R}^N \setminus \Omega$. -/
noncomputable def distBoundary (Ω : Set (Rn N)) (x : Rn N) : ℝ :=
  Metric.infDist x Ωᶜ

theorem distBoundary_def (Ω : Set (Rn N)) :
    distBoundary Ω = fun x ↦ Metric.infDist x Ωᶜ := by rfl

@[simp]
theorem distBoundary_apply (Ω : Set (Rn N)) (x : Rn N) :
    distBoundary Ω x = Metric.infDist x Ωᶜ := by rfl

/-- The inradius $R = \sup_{x \in \Omega} \mathrm{dist}(x, \mathbb{R}^N \setminus \Omega)$. -/
noncomputable def inradius (Ω : Set (Rn N)) : ℝ :=
  sSup (distBoundary Ω '' Ω)

theorem inradius_def (Ω : Set (Rn N)) :
    inradius Ω = sSup (distBoundary Ω '' Ω) := by rfl

/-- The Gagliardo seminorm $[u]_{r,p}$ in $\mathbb{R}_{\ge 0}^\infty$ over
$\mathbb{R}^N \times \mathbb{R}^N$, reusing `MeasureTheory.gagliardoSeminorm`. -/
noncomputable def gagliardo (r p : ℝ) (u : Rn N → ℝ) : ℝ≥0∞ :=
  MeasureTheory.gagliardoSeminorm N r p Set.univ volume u

theorem gagliardo_def (r p : ℝ) :
    gagliardo (N := N) r p = fun u ↦ MeasureTheory.gagliardoSeminorm N r p Set.univ volume u := by
  rfl

@[simp]
theorem gagliardo_apply (r p : ℝ) (u : Rn N → ℝ) :
    gagliardo r p u = MeasureTheory.gagliardoSeminorm N r p Set.univ volume u := by rfl

/-- Real-valued Gagliardo seminorm $[u]_{r,p} \in [0, \infty)$. -/
noncomputable def gagliardoReal (r p : ℝ) (u : Rn N → ℝ) : ℝ :=
  (gagliardo r p u).toReal

theorem gagliardoReal_def (r p : ℝ) :
    gagliardoReal (N := N) r p = fun u ↦ (gagliardo r p u).toReal := by rfl

@[simp]
theorem gagliardoReal_apply (r p : ℝ) (u : Rn N → ℝ) :
    gagliardoReal r p u = (gagliardo r p u).toReal := by rfl

/-- The space $C_0(\overline{\Omega})$ of continuous functions on $\mathbb{R}^N$ vanishing outside
$\Omega$. -/
def MemC0 (Ω : Set (Rn N)) (u : Rn N → ℝ) : Prop :=
  Continuous u ∧ ∀ x, x ∉ Ω → u x = 0

theorem memC0_def (Ω : Set (Rn N)) (u : Rn N → ℝ) :
    MemC0 Ω u = (Continuous u ∧ ∀ x, x ∉ Ω → u x = 0) := by rfl

@[simp]
theorem memC0_iff (Ω : Set (Rn N)) (u : Rn N → ℝ) :
    MemC0 Ω u ↔ Continuous u ∧ ∀ x, x ∉ Ω → u x = 0 := by exact Iff.rfl

/-- Supremum norm $\|u\|_\infty = \sup_{x \in \mathbb{R}^N} |u(x)|$. -/
noncomputable def supNorm (u : Rn N → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |u x|)

theorem supNorm_def :
    supNorm (N := N) = fun u ↦ sSup (Set.range fun x ↦ |u x|) := by rfl

@[simp]
theorem supNorm_apply (u : Rn N → ℝ) :
    supNorm u = sSup (Set.range fun x ↦ |u x|) := by rfl

/-- The $\sigma$-Hölder seminorm $|u|_\sigma = \sup_{x \neq y} \frac{|u(x)-u(y)|}{|x-y|^\sigma}$
reusing Mathlib's `nnHolderNorm`. -/
noncomputable def holderSeminorm (σ : ℝ) (u : Rn N → ℝ) : ℝ :=
  (nnHolderNorm σ.toNNReal u : ℝ)

theorem holderSeminorm_def (σ : ℝ) :
    holderSeminorm (N := N) σ = fun u ↦ (nnHolderNorm σ.toNNReal u : ℝ) := by rfl

@[simp]
theorem holderSeminorm_apply (σ : ℝ) (u : Rn N → ℝ) :
    holderSeminorm σ u = (nnHolderNorm σ.toNNReal u : ℝ) := by rfl

/-- The Hölder space $C_0^{0,\sigma}(\overline{\Omega})$ of continuous $\sigma$-Hölder functions
vanishing outside $\Omega$. -/
def MemC0Holder (Ω : Set (Rn N)) (σ : ℝ) (u : Rn N → ℝ) : Prop :=
  MemC0 Ω u ∧ MemHolder σ.toNNReal u

theorem memC0Holder_def (Ω : Set (Rn N)) (σ : ℝ) (u : Rn N → ℝ) :
    MemC0Holder Ω σ u = (MemC0 Ω u ∧ MemHolder σ.toNNReal u) := by rfl

@[simp]
theorem memC0Holder_iff (Ω : Set (Rn N)) (σ : ℝ) (u : Rn N → ℝ) :
    MemC0Holder Ω σ u ↔ MemC0 Ω u ∧ MemHolder σ.toNNReal u := by exact Iff.rfl

/-- Membership in $W^{r,p}(\Omega)$ (eq. on line 187 of `main.tex`). -/
def MemWsp (Ω : Set (Rn N)) (r p : ℝ) (u : Rn N → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
    MeasureTheory.gagliardoSeminorm N r p Ω volume u ≠ ⊤

theorem memWsp_def (Ω : Set (Rn N)) (r p : ℝ) (u : Rn N → ℝ) :
    MemWsp Ω r p u = (MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
      MeasureTheory.gagliardoSeminorm N r p Ω volume u ≠ ⊤) := by rfl

@[simp]
theorem memWsp_iff (Ω : Set (Rn N)) (r p : ℝ) (u : Rn N → ℝ) :
    MemWsp Ω r p u ↔ MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧
      MeasureTheory.gagliardoSeminorm N r p Ω volume u ≠ ⊤ := by exact Iff.rfl

/-- Membership in the continuous-representative space $W_0^{r,p}(\Omega)$ for $p > N/r$ (and
continuous functions in $W_0^{r,p}(\Omega)$ in general): continuous functions on $\mathbb{R}^N$
vanishing outside $\Omega$ with finite Gagliardo seminorm $[u]_{r,p} < \infty$. -/
def MemW0sp (Ω : Set (Rn N)) (r p : ℝ) (u : Rn N → ℝ) : Prop :=
  MemC0 Ω u ∧ gagliardo r p u ≠ ⊤

theorem memW0sp_def (Ω : Set (Rn N)) (r p : ℝ) (u : Rn N → ℝ) :
    MemW0sp Ω r p u = (MemC0 Ω u ∧ gagliardo r p u ≠ ⊤) := by rfl

@[simp]
theorem memW0sp_iff (Ω : Set (Rn N)) (r p : ℝ) (u : Rn N → ℝ) :
    MemW0sp Ω r p u ↔ MemC0 Ω u ∧ gagliardo r p u ≠ ⊤ := by exact Iff.rfl

/-! ### Standing Exponent Hypotheses $(h_1)$ and $(h_2)$ -/

/-- Standing hypotheses $(h_1)$ and $(h_2)$ on the exponent functions
$\alpha, \beta : (N/s, \infty) \to (1, \infty)$ and limit $\theta \in (0, 1)$. -/
def IsExponentPair (N : ℕ) (s : ℝ) (α β : ℝ → ℝ) (θ : ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧
    (∀ p, (N : ℝ) / s < p → 1 < α p ∧ 1 < β p ∧ α p + β p = p) ∧
    Tendsto (fun p ↦ α p / p) atTop (𝓝 θ)

theorem isExponentPair_def (N : ℕ) (s : ℝ) (α β : ℝ → ℝ) (θ : ℝ) :
    IsExponentPair N s α β θ =
      (0 < θ ∧ θ < 1 ∧
        (∀ p, (N : ℝ) / s < p → 1 < α p ∧ 1 < β p ∧ α p + β p = p) ∧
        Tendsto (fun p ↦ α p / p) atTop (𝓝 θ)) := by rfl

@[simp]
theorem isExponentPair_iff (N : ℕ) (s : ℝ) (α β : ℝ → ℝ) (θ : ℝ) :
    IsExponentPair N s α β θ ↔
      0 < θ ∧ θ < 1 ∧
        (∀ p, (N : ℝ) / s < p → 1 < α p ∧ 1 < β p ∧ α p + β p = p) ∧
        Tendsto (fun p ↦ α p / p) atTop (𝓝 θ) := by exact Iff.rfl

/-! ### System $(P_p^1)$ Spaces, Rayleigh Quotient, and Weak Solutions -/

/-- The product space $X_{s,t,p}(\Omega) = W_0^{s,p}(\Omega) \times W_0^{t,p}(\Omega)$. -/
def MemXstp (Ω : Set (Rn N)) (s t p : ℝ) (u v : Rn N → ℝ) : Prop :=
  MemW0sp Ω s p u ∧ MemW0sp Ω t p v

theorem memXstp_def (Ω : Set (Rn N)) (s t p : ℝ) (u v : Rn N → ℝ) :
    MemXstp Ω s t p u v = (MemW0sp Ω s p u ∧ MemW0sp Ω t p v) := by rfl

@[simp]
theorem memXstp_iff (Ω : Set (Rn N)) (s t p : ℝ) (u v : Rn N → ℝ) :
    MemXstp Ω s t p u v ↔ MemW0sp Ω s p u ∧ MemW0sp Ω t p v := by exact Iff.rfl

/-- The denominator functional $D_p^1(u,v) = \left(\int_\Omega |u|^{\alpha(p)}\,\mathrm{d}x\right)
|v(x_0)|^{\beta(p)}$ for system $(P_p^1)$. -/
noncomputable def denomP1 (Ω : Set (Rn N)) (p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N)
    (u v : Rn N → ℝ) : ℝ :=
  (∫ x in Ω, |u x| ^ (α p)) * |v x₀| ^ (β p)

theorem denomP1_def (Ω : Set (Rn N)) (p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) :
    denomP1 Ω p α β x₀ = fun u v ↦ (∫ x in Ω, |u x| ^ (α p)) * |v x₀| ^ (β p) := by rfl

@[simp]
theorem denomP1_apply (Ω : Set (Rn N)) (p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) :
    denomP1 Ω p α β x₀ u v = (∫ x in Ω, |u x| ^ (α p)) * |v x₀| ^ (β p) := by rfl

/-- The admissible set $X_{s,t,p}^*(\Omega)$ for system $(P_p^1)$. -/
def MemXstpStar (Ω : Set (Rn N)) (s t p : ℝ) (α : ℝ → ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) : Prop :=
  MemXstp Ω s t p u v ∧ (∫ x in Ω, |u x| ^ (α p)) * v x₀ ≠ 0

theorem memXstpStar_def (Ω : Set (Rn N)) (s t p : ℝ) (α : ℝ → ℝ) (x₀ : Rn N)
    (u v : Rn N → ℝ) :
    MemXstpStar Ω s t p α x₀ u v =
      (MemXstp Ω s t p u v ∧ (∫ x in Ω, |u x| ^ (α p)) * v x₀ ≠ 0) := by rfl

@[simp]
theorem memXstpStar_iff (Ω : Set (Rn N)) (s t p : ℝ) (α : ℝ → ℝ) (x₀ : Rn N)
    (u v : Rn N → ℝ) :
    MemXstpStar Ω s t p α x₀ u v ↔
      MemXstp Ω s t p u v ∧ (∫ x in Ω, |u x| ^ (α p)) * v x₀ ≠ 0 := by exact Iff.rfl

/-- The limiting product space $X_{s,t,\infty}(\Omega) =
C_0^{0,s}(\overline{\Omega}) \times C_0^{0,t}(\overline{\Omega})$. -/
def MemXstInf (Ω : Set (Rn N)) (s t : ℝ) (u v : Rn N → ℝ) : Prop :=
  MemC0Holder Ω s u ∧ MemC0Holder Ω t v

theorem memXstInf_def (Ω : Set (Rn N)) (s t : ℝ) (u v : Rn N → ℝ) :
    MemXstInf Ω s t u v = (MemC0Holder Ω s u ∧ MemC0Holder Ω t v) := by rfl

@[simp]
theorem memXstInf_iff (Ω : Set (Rn N)) (s t : ℝ) (u v : Rn N → ℝ) :
    MemXstInf Ω s t u v ↔ MemC0Holder Ω s u ∧ MemC0Holder Ω t v := by exact Iff.rfl

/-- The admissible limiting set $X_{s,t,\infty}^*(\Omega)$ for system $(P_p^1)$. -/
def MemXstInfStar (Ω : Set (Rn N)) (s t : ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) : Prop :=
  MemXstInf Ω s t u v ∧ supNorm u ≠ 0 ∧ v x₀ ≠ 0

theorem memXstInfStar_def (Ω : Set (Rn N)) (s t : ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) :
    MemXstInfStar Ω s t x₀ u v = (MemXstInf Ω s t u v ∧ supNorm u ≠ 0 ∧ v x₀ ≠ 0) := by rfl

@[simp]
theorem memXstInfStar_iff (Ω : Set (Rn N)) (s t : ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) :
    MemXstInfStar Ω s t x₀ u v ↔ MemXstInf Ω s t u v ∧ supNorm u ≠ 0 ∧ v x₀ ≠ 0 := by exact Iff.rfl

/-- The Rayleigh quotient $Q_{s,t,p}(u,v)$ for system $(P_p^1)$. -/
noncomputable def Qstp (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N)
    (u v : Rn N → ℝ) : ℝ :=
  ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) /
    denomP1 Ω p α β x₀ u v

theorem Qstp_def (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) :
    Qstp Ω s t p α β x₀ = fun u v ↦
      ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) /
        denomP1 Ω p α β x₀ u v := by rfl

@[simp]
theorem Qstp_apply (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) :
    Qstp Ω s t p α β x₀ u v =
      ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) /
        denomP1 Ω p α β x₀ u v := by rfl

/-- The principal eigenvalue
$\Lambda_1(p) = \inf_{(u,v) \in X_{s,t,p}^*(\Omega)} Q_{s,t,p}(u,v)$. -/
noncomputable def Lambda1 (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) : ℝ :=
  sInf {r : ℝ | ∃ u v, MemXstpStar Ω s t p α x₀ u v ∧ r = Qstp Ω s t p α β x₀ u v}

theorem Lambda1_def (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) :
    Lambda1 Ω s t p α β x₀ =
      sInf {r : ℝ | ∃ u v, MemXstpStar Ω s t p α x₀ u v ∧ r = Qstp Ω s t p α β x₀ u v} := by rfl

/-- The limiting Rayleigh quotient $G_\infty(u,v) = \max\{|u|_s, |v|_t\} /
(\|u\|_\infty^\theta |v(x_0)|^{1-\theta})$ for system $(P_p^1)$. -/
noncomputable def GInf (s t θ : ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) : ℝ :=
  max (holderSeminorm s u) (holderSeminorm t v) /
    (supNorm u ^ θ * |v x₀| ^ (1 - θ))

theorem GInf_def (s t θ : ℝ) (x₀ : Rn N) :
    GInf s t θ x₀ = fun u v ↦
      max (holderSeminorm s u) (holderSeminorm t v) / (supNorm u ^ θ * |v x₀| ^ (1 - θ)) := by rfl

@[simp]
theorem GInf_apply (s t θ : ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) :
    GInf s t θ x₀ u v =
      max (holderSeminorm s u) (holderSeminorm t v) / (supNorm u ^ θ * |v x₀| ^ (1 - θ)) := by rfl

/-- The limiting infimum $\Lambda_{1,\infty}$ for system $(P_p^1)$ (Lemma `prop1`). -/
noncomputable def Lambda1Inf (Ω : Set (Rn N)) (s t θ : ℝ) (x₀ : Rn N) : ℝ :=
  sInf {r : ℝ | ∃ u v, MemXstInfStar Ω s t x₀ u v ∧ r = GInf s t θ x₀ u v}

theorem Lambda1Inf_def (Ω : Set (Rn N)) (s t θ : ℝ) (x₀ : Rn N) :
    Lambda1Inf Ω s t θ x₀ =
      sInf {r : ℝ | ∃ u v, MemXstInfStar Ω s t x₀ u v ∧ r = GInf s t θ x₀ u v} := by rfl

/-- Normalization sphere $S_p$ for system $(P_p^1)$. -/
def MemSp (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) : Prop :=
  MemXstp Ω s t p u v ∧ denomP1 Ω p α β x₀ u v = 1

theorem memSp_def (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) :
    MemSp Ω s t p α β x₀ u v = (MemXstp Ω s t p u v ∧ denomP1 Ω p α β x₀ u v = 1) := by rfl

@[simp]
theorem memSp_iff (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) :
    MemSp Ω s t p α β x₀ u v ↔ MemXstp Ω s t p u v ∧ denomP1 Ω p α β x₀ u v = 1 := by exact Iff.rfl

/-- Limiting normalization sphere $S_\infty$ for system $(P_p^1)$. -/
def MemSInf (Ω : Set (Rn N)) (s t θ : ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) : Prop :=
  MemXstInf Ω s t u v ∧ supNorm u ^ θ * |v x₀| ^ (1 - θ) = 1

theorem memSInf_def (Ω : Set (Rn N)) (s t θ : ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) :
    MemSInf Ω s t θ x₀ u v =
      (MemXstInf Ω s t u v ∧ supNorm u ^ θ * |v x₀| ^ (1 - θ) = 1) := by rfl

@[simp]
theorem memSInf_iff (Ω : Set (Rn N)) (s t θ : ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) :
    MemSInf Ω s t θ x₀ u v ↔
      MemXstInf Ω s t u v ∧ supNorm u ^ θ * |v x₀| ^ (1 - θ) = 1 := by exact Iff.rfl

/-- The $\Gamma$-convergence functional $F_p : X_0(\Omega) \to [0, \infty]$ for $(P_p^1)$. -/
noncomputable def Fp (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N)
    (u v : Rn N → ℝ) : ℝ≥0∞ := by
  classical
  exact if MemSp Ω s t p α β x₀ u v then
    ENNReal.ofReal ((Qstp Ω s t p α β x₀ u v) ^ (1 / p))
  else ⊤

theorem Fp_of_memSp {Ω : Set (Rn N)} {s t p : ℝ} {α β : ℝ → ℝ} {x₀ : Rn N} {u v : Rn N → ℝ}
    (h : MemSp Ω s t p α β x₀ u v) :
    Fp Ω s t p α β x₀ u v = ENNReal.ofReal ((Qstp Ω s t p α β x₀ u v) ^ (1 / p)) := by
  classical
  rw [Fp]; simp only [h, ↓reduceIte]

theorem Fp_of_not_memSp {Ω : Set (Rn N)} {s t p : ℝ} {α β : ℝ → ℝ} {x₀ : Rn N} {u v : Rn N → ℝ}
    (h : ¬ MemSp Ω s t p α β x₀ u v) :
    Fp Ω s t p α β x₀ u v = ⊤ := by
  classical
  rw [Fp]; simp only [h, ↓reduceIte]

/-- The limiting functional $F_\infty : X_0(\Omega) \to [0, \infty]$ for $(P_p^1)$. -/
noncomputable def FInf (Ω : Set (Rn N)) (s t θ : ℝ) (x₀ : Rn N) (u v : Rn N → ℝ) : ℝ≥0∞ := by
  classical
  exact if MemSInf Ω s t θ x₀ u v then ENNReal.ofReal (GInf s t θ x₀ u v) else ⊤

theorem FInf_of_memSInf {Ω : Set (Rn N)} {s t θ : ℝ} {x₀ : Rn N} {u v : Rn N → ℝ}
    (h : MemSInf Ω s t θ x₀ u v) :
    FInf Ω s t θ x₀ u v = ENNReal.ofReal (GInf s t θ x₀ u v) := by
  classical
  rw [FInf]; simp only [h, ↓reduceIte]

theorem FInf_of_not_memSInf {Ω : Set (Rn N)} {s t θ : ℝ} {x₀ : Rn N} {u v : Rn N → ℝ}
    (h : ¬ MemSInf Ω s t θ x₀ u v) :
    FInf Ω s t θ x₀ u v = ⊤ := by
  classical
  rw [FInf]; simp only [h, ↓reduceIte]

/-- The signed power map $J_p(a) = |a|^{p-2} a$ (vanishing at $a = 0$). -/
noncomputable def signedPow (p a : ℝ) : ℝ :=
  if a = 0 then 0 else |a| ^ (p - 2) * a

theorem signedPow_def (p a : ℝ) :
    signedPow p a = if a = 0 then 0 else |a| ^ (p - 2) * a := by rfl

@[simp]
theorem signedPow_zero (p : ℝ) : signedPow p 0 = 0 := by
  simp [signedPow]

/-- Weak pairing $\langle (-\Delta_p)^r u, \varphi \rangle$ over $\mathbb{R}^N \times \mathbb{R}^N$.
-/
noncomputable def fracPLapPairing (r p : ℝ) (u φ : Rn N → ℝ) : ℝ :=
  ∫ z : Rn N × Rn N,
    signedPow p (u z.1 - u z.2) * (φ z.1 - φ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) + r * p)
      ∂(volume.prod volume)

theorem fracPLapPairing_def (r p : ℝ) (u φ : Rn N → ℝ) :
    fracPLapPairing r p u φ =
      ∫ z : Rn N × Rn N,
        signedPow p (u z.1 - u z.2) * (φ z.1 - φ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) + r * p)
          ∂(volume.prod volume) := by rfl

/-- Weak solution to system $(P_p^1)$ (Definition 1, `main.tex:241-248`, with the missing
$\int_\Omega$ restored on the first RHS term as in `main.tex:237`). -/
def IsWeakSolP1 (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) (lam : ℝ)
    (u v : Rn N → ℝ) : Prop :=
  MemXstp Ω s t p u v ∧
    ∀ φ ψ, MemXstp Ω s t p φ ψ →
      fracPLapPairing s p u φ + fracPLapPairing t p v ψ =
        lam * (α p * (∫ x in Ω, signedPow (α p) (u x) * φ x) * |v x₀| ^ (β p) +
          β p * (∫ x in Ω, |u x| ^ (α p)) * signedPow (β p) (v x₀) * ψ x₀)

theorem isWeakSolP1_def (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) (lam : ℝ)
    (u v : Rn N → ℝ) :
    IsWeakSolP1 Ω s t p α β x₀ lam u v =
      (MemXstp Ω s t p u v ∧
        ∀ φ ψ, MemXstp Ω s t p φ ψ →
          fracPLapPairing s p u φ + fracPLapPairing t p v ψ =
            lam * (α p * (∫ x in Ω, signedPow (α p) (u x) * φ x) * |v x₀| ^ (β p) +
              β p * (∫ x in Ω, |u x| ^ (α p)) * signedPow (β p) (v x₀) * ψ x₀)) := by rfl

/-! ### Pointwise Operators and Viscosity Solutions -/

/-- The paper's literal pointwise operator $\mathcal{L}_{\sigma,p} \varphi(x) =
2 \int_{\mathbb{R}^N} \frac{|\varphi(x)-\varphi(y)|^{p-2}(\varphi(x)-\varphi(y))}
{|x-y|^{N+\sigma p}}\,\mathrm{d}y$ (`main.tex:329`), which has the sign of $(-\Delta_p)^\sigma$.
-/
noncomputable def fracPLapPointwise (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) : ℝ :=
  2 * ∫ y : Rn N, signedPow p (φ x - φ y) / ‖x - y‖ ^ ((N : ℝ) + σ * p)

theorem fracPLapPointwise_def (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) :
    fracPLapPointwise σ p φ x =
      2 * ∫ y : Rn N, signedPow p (φ x - φ y) / ‖x - y‖ ^ ((N : ℝ) + σ * p) := by rfl

/-- Sign-consistent Lindgren–Lindqvist operator $L_{\sigma,p} = -(-\Delta_p)^\sigma$, using
$\varphi(y) - \varphi(x)$ so that supersolutions satisfy $L_{\sigma,p} \varphi \le f$. -/
noncomputable def LSp (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) : ℝ :=
  -fracPLapPointwise σ p φ x

theorem LSp_def (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) :
    LSp σ p φ x = -fracPLapPointwise σ p φ x := by rfl

@[simp]
theorem LSp_apply (σ p : ℝ) (φ : Rn N → ℝ) (x : Rn N) :
    LSp σ p φ x = -fracPLapPointwise σ p φ x := by rfl

/-- Paper's literal upper operator $(\mathcal{L}_{\sigma,\infty}^+ u)(x) =
\sup_{y \neq x} \frac{u(x) - u(y)}{|x - y|^\sigma}$ (`main.tex:344`). -/
noncomputable def LInfPlusLiteral (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) : ℝ :=
  sSup ((fun y ↦ (u x - u y) / ‖x - y‖ ^ σ) '' {y : Rn N | y ≠ x})

theorem LInfPlusLiteral_def (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) :
    LInfPlusLiteral σ u x =
      sSup ((fun y ↦ (u x - u y) / ‖x - y‖ ^ σ) '' {y : Rn N | y ≠ x}) := by rfl

/-- Paper's literal lower operator $(\mathcal{L}_{\sigma,\infty}^- u)(x) =
\inf_{y \neq x} \frac{u(x) - u(y)}{|x - y|^\sigma}$ (`main.tex:344`). -/
noncomputable def LInfMinusLiteral (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) : ℝ :=
  sInf ((fun y ↦ (u x - u y) / ‖x - y‖ ^ σ) '' {y : Rn N | y ≠ x})

theorem LInfMinusLiteral_def (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) :
    LInfMinusLiteral σ u x =
      sInf ((fun y ↦ (u x - u y) / ‖x - y‖ ^ σ) '' {y : Rn N | y ≠ x}) := by rfl

/-- Paper's literal Hölder $\infty$-Laplacian $\mathcal{L}_{\sigma,\infty} =
\mathcal{L}_{\sigma,\infty}^+ + \mathcal{L}_{\sigma,\infty}^-$ (`main.tex:341`). -/
noncomputable def LInfLiteral (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) : ℝ :=
  LInfPlusLiteral σ u x + LInfMinusLiteral σ u x

theorem LInfLiteral_def (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) :
    LInfLiteral σ u x = LInfPlusLiteral σ u x + LInfMinusLiteral σ u x := by rfl

/-- Sign-consistent Lindgren–Lindqvist upper operator
$L_{\sigma,\infty}^+ u(x) = \sup_{y \neq x} \frac{u(y) - u(x)}{|x - y|^\sigma}$. -/
noncomputable def LInfPlus (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) : ℝ :=
  sSup ((fun y ↦ (u y - u x) / ‖x - y‖ ^ σ) '' {y : Rn N | y ≠ x})

theorem LInfPlus_def (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) :
    LInfPlus σ u x =
      sSup ((fun y ↦ (u y - u x) / ‖x - y‖ ^ σ) '' {y : Rn N | y ≠ x}) := by rfl

/-- Sign-consistent Lindgren–Lindqvist lower operator
$L_{\sigma,\infty}^- u(x) = \inf_{y \neq x} \frac{u(y) - u(x)}{|x - y|^\sigma}$. -/
noncomputable def LInfMinus (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) : ℝ :=
  sInf ((fun y ↦ (u y - u x) / ‖x - y‖ ^ σ) '' {y : Rn N | y ≠ x})

theorem LInfMinus_def (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) :
    LInfMinus σ u x =
      sInf ((fun y ↦ (u y - u x) / ‖x - y‖ ^ σ) '' {y : Rn N | y ≠ x}) := by rfl

/-- Sign-consistent Lindgren–Lindqvist Hölder $\infty$-Laplacian
$L_{\sigma,\infty} u(x) = L_{\sigma,\infty}^+ u(x) + L_{\sigma,\infty}^- u(x)$. -/
noncomputable def LInf (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) : ℝ :=
  LInfPlus σ u x + LInfMinus σ u x

theorem LInf_def (σ : ℝ) (u : Rn N → ℝ) (x : Rn N) :
    LInf σ u x = LInfPlus σ u x + LInfMinus σ u x := by rfl

/-- Test function class $C_0^1(\mathbb{R}^N)$: continuously differentiable with compact support. -/
def IsC01 (φ : Rn N → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ

theorem isC01_def (φ : Rn N → ℝ) :
    IsC01 φ = (ContDiff ℝ 1 φ ∧ HasCompactSupport φ) := by rfl

@[simp]
theorem isC01_iff (φ : Rn N → ℝ) :
    IsC01 φ ↔ ContDiff ℝ 1 φ ∧ HasCompactSupport φ := by exact Iff.rfl

/-- Viscosity supersolution of `Op u = rhs` in `U ⊆ Ω` with exterior zero boundary condition
(Definition 2, `main.tex:356-362`): `Op φ z ≤ rhs z` whenever `φ ∈ C_0^1(ℝ^N)` touches `u`
from below at `z ∈ U`. -/
def IsViscSupersol (Ω U : Set (Rn N)) (Op : (Rn N → ℝ) → Rn N → ℝ) (rhs : Rn N → ℝ)
    (u : Rn N → ℝ) : Prop :=
  MemC0 Ω u ∧
    ∀ z ∈ U, ∀ φ : Rn N → ℝ, IsC01 φ → φ z = u z → (∀ x, φ x ≤ u x) → Op φ z ≤ rhs z

theorem isViscSupersol_def (Ω U : Set (Rn N)) (Op : (Rn N → ℝ) → Rn N → ℝ) (rhs : Rn N → ℝ)
    (u : Rn N → ℝ) :
    IsViscSupersol Ω U Op rhs u =
      (MemC0 Ω u ∧
        ∀ z ∈ U, ∀ φ : Rn N → ℝ, IsC01 φ → φ z = u z → (∀ x, φ x ≤ u x) →
          Op φ z ≤ rhs z) := by rfl

/-- Viscosity subsolution of `Op u = rhs` in `U ⊆ Ω` with exterior zero boundary condition
(Definition 2, `main.tex:364-369`): `Op φ z ≥ rhs z` whenever `φ ∈ C_0^1(ℝ^N)` touches `u`
from above at `z ∈ U`. -/
def IsViscSubsol (Ω U : Set (Rn N)) (Op : (Rn N → ℝ) → Rn N → ℝ) (rhs : Rn N → ℝ)
    (u : Rn N → ℝ) : Prop :=
  MemC0 Ω u ∧
    ∀ z ∈ U, ∀ φ : Rn N → ℝ, IsC01 φ → φ z = u z → (∀ x, u x ≤ φ x) → rhs z ≤ Op φ z

theorem isViscSubsol_def (Ω U : Set (Rn N)) (Op : (Rn N → ℝ) → Rn N → ℝ) (rhs : Rn N → ℝ)
    (u : Rn N → ℝ) :
    IsViscSubsol Ω U Op rhs u =
      (MemC0 Ω u ∧
        ∀ z ∈ U, ∀ φ : Rn N → ℝ, IsC01 φ → φ z = u z → (∀ x, u x ≤ φ x) →
          rhs z ≤ Op φ z) := by rfl

/-- Viscosity solution of `Op u = rhs` in `U ⊆ Ω` (Definition 2, `main.tex:371-372`). -/
def IsViscSol (Ω U : Set (Rn N)) (Op : (Rn N → ℝ) → Rn N → ℝ) (rhs : Rn N → ℝ)
    (u : Rn N → ℝ) : Prop :=
  IsViscSupersol Ω U Op rhs u ∧ IsViscSubsol Ω U Op rhs u

theorem isViscSol_def (Ω U : Set (Rn N)) (Op : (Rn N → ℝ) → Rn N → ℝ) (rhs : Rn N → ℝ)
    (u : Rn N → ℝ) :
    IsViscSol Ω U Op rhs u = (IsViscSupersol Ω U Op rhs u ∧ IsViscSubsol Ω U Op rhs u) := by rfl

@[simp]
theorem isViscSol_iff (Ω U : Set (Rn N)) (Op : (Rn N → ℝ) → Rn N → ℝ) (rhs : Rn N → ℝ)
    (u : Rn N → ℝ) :
    IsViscSol Ω U Op rhs u ↔ IsViscSupersol Ω U Op rhs u ∧ IsViscSubsol Ω U Op rhs u := by
  exact Iff.rfl

/-! ### System $(P_p^2)$ Definitions (Section 6) -/

/-- The denominator functional $D_p^2(u,v) = |u(x_1)|^{\alpha(p)} |v(x_2)|^{\beta(p)}$ for
system $(P_p^2)$. -/
noncomputable def denomP2 (p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) : ℝ :=
  |u x₁| ^ (α p) * |v x₂| ^ (β p)

theorem denomP2_def (p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) :
    denomP2 p α β x₁ x₂ = fun u v ↦ |u x₁| ^ (α p) * |v x₂| ^ (β p) := by rfl

@[simp]
theorem denomP2_apply (p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    denomP2 p α β x₁ x₂ u v = |u x₁| ^ (α p) * |v x₂| ^ (β p) := by rfl

/-- Admissible set $X_{s,t,p}^{*,2}(\Omega)$ for system $(P_p^2)$. -/
def MemXstpStar2 (Ω : Set (Rn N)) (s t p : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) : Prop :=
  MemXstp Ω s t p u v ∧ u x₁ ≠ 0 ∧ v x₂ ≠ 0

theorem memXstpStar2_def (Ω : Set (Rn N)) (s t p : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    MemXstpStar2 Ω s t p x₁ x₂ u v = (MemXstp Ω s t p u v ∧ u x₁ ≠ 0 ∧ v x₂ ≠ 0) := by rfl

@[simp]
theorem memXstpStar2_iff (Ω : Set (Rn N)) (s t p : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    MemXstpStar2 Ω s t p x₁ x₂ u v ↔ MemXstp Ω s t p u v ∧ u x₁ ≠ 0 ∧ v x₂ ≠ 0 := by exact Iff.rfl

/-- Admissible limiting set $X_{s,t,\infty}^{*,2}(\Omega)$ for system $(P_p^2)$. -/
def MemXstInfStar2 (Ω : Set (Rn N)) (s t : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) : Prop :=
  MemXstInf Ω s t u v ∧ u x₁ ≠ 0 ∧ v x₂ ≠ 0

theorem memXstInfStar2_def (Ω : Set (Rn N)) (s t : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    MemXstInfStar2 Ω s t x₁ x₂ u v = (MemXstInf Ω s t u v ∧ u x₁ ≠ 0 ∧ v x₂ ≠ 0) := by rfl

@[simp]
theorem memXstInfStar2_iff (Ω : Set (Rn N)) (s t : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    MemXstInfStar2 Ω s t x₁ x₂ u v ↔ MemXstInf Ω s t u v ∧ u x₁ ≠ 0 ∧ v x₂ ≠ 0 := by exact Iff.rfl

/-- Rayleigh quotient $Q_{s,t,p}^{(2)}(u,v)$ for system $(P_p^2)$. -/
noncomputable def Qstp2 (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) : ℝ :=
  ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) /
    denomP2 p α β x₁ x₂ u v

theorem Qstp2_def (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) :
    Qstp2 s t p α β x₁ x₂ = fun u v ↦
      ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) /
        denomP2 p α β x₁ x₂ u v := by rfl

@[simp]
theorem Qstp2_apply (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    Qstp2 s t p α β x₁ x₂ u v =
      ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) /
        denomP2 p α β x₁ x₂ u v := by rfl

/-- Principal eigenvalue $\Lambda_1^{(2)}(p)$ for system $(P_p^2)$. -/
noncomputable def Lambda1_2 (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) : ℝ :=
  sInf {r : ℝ | ∃ u v, MemXstpStar2 Ω s t p x₁ x₂ u v ∧ r = Qstp2 s t p α β x₁ x₂ u v}

theorem Lambda1_2_def (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) :
    Lambda1_2 Ω s t p α β x₁ x₂ =
      sInf {r : ℝ | ∃ u v, MemXstpStar2 Ω s t p x₁ x₂ u v ∧ r = Qstp2 s t p α β x₁ x₂ u v} := by
  rfl

/-- Limiting quotient $G_\infty^{(2)}(u,v)$ for system $(P_p^2)$. -/
noncomputable def GInf2 (s t θ : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) : ℝ :=
  max (holderSeminorm s u) (holderSeminorm t v) / (|u x₁| ^ θ * |v x₂| ^ (1 - θ))

theorem GInf2_def (s t θ : ℝ) (x₁ x₂ : Rn N) :
    GInf2 s t θ x₁ x₂ = fun u v ↦
      max (holderSeminorm s u) (holderSeminorm t v) / (|u x₁| ^ θ * |v x₂| ^ (1 - θ)) := by rfl

@[simp]
theorem GInf2_apply (s t θ : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    GInf2 s t θ x₁ x₂ u v =
      max (holderSeminorm s u) (holderSeminorm t v) / (|u x₁| ^ θ * |v x₂| ^ (1 - θ)) := by rfl

/-- Limiting infimum $\Lambda_{1,\infty}^{(2)}$ for system $(P_p^2)$. -/
noncomputable def Lambda1Inf_2 (Ω : Set (Rn N)) (s t θ : ℝ) (x₁ x₂ : Rn N) : ℝ :=
  sInf {r : ℝ | ∃ u v, MemXstInfStar2 Ω s t x₁ x₂ u v ∧ r = GInf2 s t θ x₁ x₂ u v}

theorem Lambda1Inf_2_def (Ω : Set (Rn N)) (s t θ : ℝ) (x₁ x₂ : Rn N) :
    Lambda1Inf_2 Ω s t θ x₁ x₂ =
      sInf {r : ℝ | ∃ u v, MemXstInfStar2 Ω s t x₁ x₂ u v ∧ r = GInf2 s t θ x₁ x₂ u v} := by rfl

/-- Normalization sphere $S_p^{(2)}$ for system $(P_p^2)$. -/
def MemSp2 (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) : Prop :=
  MemXstp Ω s t p u v ∧ denomP2 p α β x₁ x₂ u v = 1

theorem memSp2_def (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    MemSp2 Ω s t p α β x₁ x₂ u v = (MemXstp Ω s t p u v ∧ denomP2 p α β x₁ x₂ u v = 1) := by rfl

@[simp]
theorem memSp2_iff (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    MemSp2 Ω s t p α β x₁ x₂ u v ↔ MemXstp Ω s t p u v ∧ denomP2 p α β x₁ x₂ u v = 1 := by
  exact Iff.rfl

/-- Limiting normalization sphere $S_\infty^{(2)}$ for system $(P_p^2)$. -/
def MemSInf2 (Ω : Set (Rn N)) (s t θ : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) : Prop :=
  MemXstInf Ω s t u v ∧ |u x₁| ^ θ * |v x₂| ^ (1 - θ) = 1

theorem memSInf2_def (Ω : Set (Rn N)) (s t θ : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    MemSInf2 Ω s t θ x₁ x₂ u v =
      (MemXstInf Ω s t u v ∧ |u x₁| ^ θ * |v x₂| ^ (1 - θ) = 1) := by rfl

@[simp]
theorem memSInf2_iff (Ω : Set (Rn N)) (s t θ : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    MemSInf2 Ω s t θ x₁ x₂ u v ↔
      MemXstInf Ω s t u v ∧ |u x₁| ^ θ * |v x₂| ^ (1 - θ) = 1 := by exact Iff.rfl

/-- $\Gamma$-convergence functional $F_p^{(2)}$ for system $(P_p^2)$. -/
noncomputable def Fp2 (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N)
    (u v : Rn N → ℝ) : ℝ≥0∞ := by
  classical
  exact if MemSp2 Ω s t p α β x₁ x₂ u v then
    ENNReal.ofReal ((Qstp2 s t p α β x₁ x₂ u v) ^ (1 / p))
  else ⊤

theorem Fp2_of_memSp2 {Ω : Set (Rn N)} {s t p : ℝ} {α β : ℝ → ℝ} {x₁ x₂ : Rn N} {u v : Rn N → ℝ}
    (h : MemSp2 Ω s t p α β x₁ x₂ u v) :
    Fp2 Ω s t p α β x₁ x₂ u v = ENNReal.ofReal ((Qstp2 s t p α β x₁ x₂ u v) ^ (1 / p)) := by
  classical
  rw [Fp2]; simp only [h, ↓reduceIte]

theorem Fp2_of_not_memSp2 {Ω : Set (Rn N)} {s t p : ℝ} {α β : ℝ → ℝ} {x₁ x₂ : Rn N}
    {u v : Rn N → ℝ} (h : ¬ MemSp2 Ω s t p α β x₁ x₂ u v) :
    Fp2 Ω s t p α β x₁ x₂ u v = ⊤ := by
  classical
  rw [Fp2]; simp only [h, ↓reduceIte]

/-- Limiting functional $F_\infty^{(2)}$ for system $(P_p^2)$. -/
noncomputable def FInf2 (Ω : Set (Rn N)) (s t θ : ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) : ℝ≥0∞ := by
  classical
  exact if MemSInf2 Ω s t θ x₁ x₂ u v then ENNReal.ofReal (GInf2 s t θ x₁ x₂ u v) else ⊤

theorem FInf2_of_memSInf2 {Ω : Set (Rn N)} {s t θ : ℝ} {x₁ x₂ : Rn N} {u v : Rn N → ℝ}
    (h : MemSInf2 Ω s t θ x₁ x₂ u v) :
    FInf2 Ω s t θ x₁ x₂ u v = ENNReal.ofReal (GInf2 s t θ x₁ x₂ u v) := by
  classical
  rw [FInf2]; simp only [h, ↓reduceIte]

theorem FInf2_of_not_memSInf2 {Ω : Set (Rn N)} {s t θ : ℝ} {x₁ x₂ : Rn N} {u v : Rn N → ℝ}
    (h : ¬ MemSInf2 Ω s t θ x₁ x₂ u v) :
    FInf2 Ω s t θ x₁ x₂ u v = ⊤ := by
  classical
  rw [FInf2]; simp only [h, ↓reduceIte]

/-- Weak solution to system $(P_p^2)$ (Definition 3, `main.tex:748-755`, with the second
operator exponent corrected from $s$ to $t$ as in `main.tex:741`). -/
def IsWeakSolP2 (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) (lam : ℝ)
    (u v : Rn N → ℝ) : Prop :=
  MemXstp Ω s t p u v ∧
    ∀ φ ψ, MemXstp Ω s t p φ ψ →
      fracPLapPairing s p u φ + fracPLapPairing t p v ψ =
        lam * (α p * signedPow (α p) (u x₁) * |v x₂| ^ (β p) * φ x₁ +
          β p * |u x₁| ^ (α p) * signedPow (β p) (v x₂) * ψ x₂)

theorem isWeakSolP2_def (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) (lam : ℝ)
    (u v : Rn N → ℝ) :
    IsWeakSolP2 Ω s t p α β x₁ x₂ lam u v =
      (MemXstp Ω s t p u v ∧
        ∀ φ ψ, MemXstp Ω s t p φ ψ →
          fracPLapPairing s p u φ + fracPLapPairing t p v ψ =
            lam * (α p * signedPow (α p) (u x₁) * |v x₂| ^ (β p) * φ x₁ +
              β p * |u x₁| ^ (α p) * signedPow (β p) (v x₂) * ψ x₂)) := by rfl

/-! ### Maximum-Point Variation $(P_\infty^1)$ (Remark 7) -/

/-- Denominator functional $(\int_\Omega |u|^{\alpha(p)}\,\mathrm{d}x) \|v\|_\infty^{\beta(p)}$
for the maximum-point variation $(P_\infty^1)$ in Remark 7 (`main.tex:725-735`). -/
noncomputable def denomVar (Ω : Set (Rn N)) (p : ℝ) (α β : ℝ → ℝ) (u v : Rn N → ℝ) : ℝ :=
  (∫ x in Ω, |u x| ^ (α p)) * supNorm v ^ (β p)

theorem denomVar_def (Ω : Set (Rn N)) (p : ℝ) (α β : ℝ → ℝ) :
    denomVar Ω p α β = fun u v ↦ (∫ x in Ω, |u x| ^ (α p)) * supNorm v ^ (β p) := by rfl

@[simp]
theorem denomVar_apply (Ω : Set (Rn N)) (p : ℝ) (α β : ℝ → ℝ) (u v : Rn N → ℝ) :
    denomVar Ω p α β u v = (∫ x in Ω, |u x| ^ (α p)) * supNorm v ^ (β p) := by rfl

/-- Admissible set for the maximum-point variation $(P_\infty^1)$. -/
def MemXstpStarVar (Ω : Set (Rn N)) (s t p : ℝ) (α : ℝ → ℝ) (u v : Rn N → ℝ) : Prop :=
  MemXstp Ω s t p u v ∧ (∫ x in Ω, |u x| ^ (α p)) ≠ 0 ∧ supNorm v ≠ 0

theorem memXstpStarVar_def (Ω : Set (Rn N)) (s t p : ℝ) (α : ℝ → ℝ) (u v : Rn N → ℝ) :
    MemXstpStarVar Ω s t p α u v =
      (MemXstp Ω s t p u v ∧ (∫ x in Ω, |u x| ^ (α p)) ≠ 0 ∧ supNorm v ≠ 0) := by rfl

@[simp]
theorem memXstpStarVar_iff (Ω : Set (Rn N)) (s t p : ℝ) (α : ℝ → ℝ) (u v : Rn N → ℝ) :
    MemXstpStarVar Ω s t p α u v ↔
      MemXstp Ω s t p u v ∧ (∫ x in Ω, |u x| ^ (α p)) ≠ 0 ∧ supNorm v ≠ 0 := by exact Iff.rfl

/-- Rayleigh quotient for the maximum-point variation $(P_\infty^1)$. -/
noncomputable def QstpVar (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (u v : Rn N → ℝ) : ℝ :=
  ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) /
    denomVar Ω p α β u v

theorem QstpVar_def (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) :
    QstpVar Ω s t p α β = fun u v ↦
      ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) /
        denomVar Ω p α β u v := by rfl

@[simp]
theorem QstpVar_apply (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) (u v : Rn N → ℝ) :
    QstpVar Ω s t p α β u v =
      ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) /
        denomVar Ω p α β u v := by rfl

/-- Principal eigenvalue $\Lambda_1^{\mathrm{var}}(p)$ for $(P_\infty^1)$. -/
noncomputable def Lambda1Var (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u v, MemXstpStarVar Ω s t p α u v ∧ r = QstpVar Ω s t p α β u v}

theorem Lambda1Var_def (Ω : Set (Rn N)) (s t p : ℝ) (α β : ℝ → ℝ) :
    Lambda1Var Ω s t p α β =
      sInf {r : ℝ | ∃ u v, MemXstpStarVar Ω s t p α u v ∧ r = QstpVar Ω s t p α β u v} := by rfl

/-- Limiting admissible set for $(P_\infty^1)$. -/
def MemXstInfStarVar (Ω : Set (Rn N)) (s t : ℝ) (u v : Rn N → ℝ) : Prop :=
  MemXstInf Ω s t u v ∧ supNorm u ≠ 0 ∧ supNorm v ≠ 0

theorem memXstInfStarVar_def (Ω : Set (Rn N)) (s t : ℝ) (u v : Rn N → ℝ) :
    MemXstInfStarVar Ω s t u v =
      (MemXstInf Ω s t u v ∧ supNorm u ≠ 0 ∧ supNorm v ≠ 0) := by rfl

@[simp]
theorem memXstInfStarVar_iff (Ω : Set (Rn N)) (s t : ℝ) (u v : Rn N → ℝ) :
    MemXstInfStarVar Ω s t u v ↔
      MemXstInf Ω s t u v ∧ supNorm u ≠ 0 ∧ supNorm v ≠ 0 := by exact Iff.rfl

/-- Limiting quotient $G_\infty^{\mathrm{var}}(u,v) = \max\{|u|_s, |v|_t\} /
(\|u\|_\infty^\theta \|v\|_\infty^{1-\theta})$ for $(P_\infty^1)$. -/
noncomputable def GInfVar (s t θ : ℝ) (u v : Rn N → ℝ) : ℝ :=
  max (holderSeminorm s u) (holderSeminorm t v) / (supNorm u ^ θ * supNorm v ^ (1 - θ))

theorem GInfVar_def (s t θ : ℝ) :
    GInfVar (N := N) s t θ = fun u v ↦
      max (holderSeminorm s u) (holderSeminorm t v) /
        (supNorm u ^ θ * supNorm v ^ (1 - θ)) := by rfl

@[simp]
theorem GInfVar_apply (s t θ : ℝ) (u v : Rn N → ℝ) :
    GInfVar s t θ u v =
      max (holderSeminorm s u) (holderSeminorm t v) /
        (supNorm u ^ θ * supNorm v ^ (1 - θ)) := by rfl

/-- Limiting infimum $\Lambda_{1,\infty}^{\mathrm{var}}$ for $(P_\infty^1)$. -/
noncomputable def Lambda1InfVar (Ω : Set (Rn N)) (s t θ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u v, MemXstInfStarVar Ω s t u v ∧ r = GInfVar s t θ u v}

theorem Lambda1InfVar_def (Ω : Set (Rn N)) (s t θ : ℝ) :
    Lambda1InfVar Ω s t θ =
      sInf {r : ℝ | ∃ u v, MemXstInfStarVar Ω s t u v ∧ r = GInfVar s t θ u v} := by rfl

end

end Papers.arxiv_2304_00315
