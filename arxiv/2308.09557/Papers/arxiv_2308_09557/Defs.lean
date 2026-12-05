module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Filipów, Adam Kwela, "Spaces not
   distinguishing ideal pointwise and $\sigma$-uniform convergence", arXiv:2308.09557 (v1),
   https://arxiv.org/abs/2308.09557. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.ClassicalIdeals
public import PaperLib.SetTheory.Cardinal.BartoszynskiAdditivity
public import Mathlib.Topology.Separation.Basic

/-!
# Definitions for `arXiv:2308.09557v1`: Ideal Convergences, Distinguishing Classes, and Cardinals

This module formalizes the foundational definitions and notations of Rafał Filipów and Adam Kwela,
*Spaces not distinguishing ideal pointwise and $\sigma$-uniform convergence* (`arXiv:2308.09557v1`):

1. **Ideal convergences of real sequences and function sequences** (`paper.tex:338-356`):
   `IdealTendstoZero`, `TendstoIdealPointwise`, `TendstoIdealUniform`, `TendstoIdealUniformOn`,
   `TendstoIdealSigmaUniform`, and `TendstoIdealQuasiNormal`, together with subspace restriction
   helpers.
2. **Classes $(\alpha, \beta)$ and minimal distinguishing cardinalities $\mathrm{non}(\alpha,
   \beta)$** (`paper.tex:369-388`): `InConvClass` (normal Hausdorff spaces $X$, i.e. `T4Space X` per
   `paper.tex:365`, on which continuous function sequences do not distinguish $\alpha$ and $\beta$)
   and `nonConv` in `WithTop Cardinal.{0}` (matching $\min \emptyset = \infty$, `paper.tex:748`).
3. **Ideal sequence families and combinatorial cardinals** (`paper.tex:750-782`):
   `hatPI` ($\widehat{\mathcal{P}}_{\mathcal{I}}$), `partI` ($\mathcal{P}_{\mathcal{I}}$),
   `monoI` ($\mathcal{M}_{\mathcal{I}}$), `bSubS` / `bSubSOne` ($\mathfrak{b}_s$),
   `bSigma` / `bSigmaOne` ($\mathfrak{b}_\sigma$), and `addOmega` / `addOmegaOne`
   ($\mathrm{add}_\omega$).
4. **Vojtáš binary relations and bounding numbers** (`paper.tex:1983-2048`):
   `VojtasRel`, `VojtasRel.restrict`, `IsVojtasUnbounded`, `IsVojtasBounded`, `vojtasB`,
   the concrete relations `succeqRel` ($\succeq$), `leOmegaRel` ($\le^\omega$), `leIdealRel`
   ($\le_{\mathcal{I}}$), `ltIdealRel` ($<_{\mathcal{I}}$), `geIdealRel` ($\ge_{\mathcal{I}}$),
   `gtIdealRel` ($>_{\mathcal{I}}$), and the ideal function spaces `cSet`
   ($\mathcal{C}_{\mathcal{I}}$) and `dSet` ($\mathcal{D}_{\mathcal{I}}$).

## Main declarations

- `Papers.arxiv_2308_09557.IdealTendstoZero`,
  `Papers.arxiv_2308_09557.TendstoIdealPointwise`,
  `Papers.arxiv_2308_09557.TendstoIdealUniform`,
  `Papers.arxiv_2308_09557.TendstoIdealUniformOn`,
  `Papers.arxiv_2308_09557.TendstoIdealSigmaUniform`,
  `Papers.arxiv_2308_09557.TendstoIdealQuasiNormal`
- `Papers.arxiv_2308_09557.InConvClass`, `Papers.arxiv_2308_09557.nonConv`
- `Papers.arxiv_2308_09557.hatPI`, `Papers.arxiv_2308_09557.partI`,
  `Papers.arxiv_2308_09557.monoI`, `Papers.arxiv_2308_09557.bSubS`,
  `Papers.arxiv_2308_09557.bSubSOne`, `Papers.arxiv_2308_09557.bSigma`,
  `Papers.arxiv_2308_09557.bSigmaOne`, `Papers.arxiv_2308_09557.addOmega`,
  `Papers.arxiv_2308_09557.addOmegaOne`
- `Papers.arxiv_2308_09557.VojtasRel`, `Papers.arxiv_2308_09557.IsVojtasUnbounded`,
  `Papers.arxiv_2308_09557.IsVojtasBounded`, `Papers.arxiv_2308_09557.vojtasB`,
  `Papers.arxiv_2308_09557.succeqRel`, `Papers.arxiv_2308_09557.leOmegaRel`,
  `Papers.arxiv_2308_09557.leIdealRel`, `Papers.arxiv_2308_09557.ltIdealRel`,
  `Papers.arxiv_2308_09557.geIdealRel`, `Papers.arxiv_2308_09557.gtIdealRel`,
  `Papers.arxiv_2308_09557.cSet`, `Papers.arxiv_2308_09557.dSet`

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`):
- Subsection 2.2 (`\label{ConvDef}`, `paper.tex:338-356`): `IdealTendstoZero`,
  `TendstoIdealPointwise`, `TendstoIdealUniform`, `TendstoIdealUniformOn`,
  `TendstoIdealSigmaUniform`, `TendstoIdealQuasiNormal`.
- Subsection 2.3 (`paper.tex:369-388`): `InConvClass`, `nonConv`.
- Section 4 Notation & Definition (`paper.tex:750-782`): `hatPI`, `partI`, `monoI`, `bSubS`,
  `bSubSOne`, `bSigma`, `bSigmaOne`, `addOmega`, `addOmegaOne`.
- Section 7 Definition & Notation (`paper.tex:1986-2048`): `VojtasRel`, `VojtasRel.restrict`,
  `IsVojtasUnbounded`, `IsVojtasBounded`, `vojtasB`, `succeqRel`, `leOmegaRel`, `leIdealRel`,
  `ltIdealRel`, `geIdealRel`, `gtIdealRel`, `cSet`, `dSet`.

## Implementation notes

In Section 7 (`paper.tex:1986-1987`), Vojtáš's bounding number $\mathfrak{b}(R)$ is introduced with
projection domain $\mathrm{dom}(R) = \{x \mid \exists y, (x, y) \in R\}$ rather than Vojtáš's
prescribed domain/range triple $(A, B, R \subseteq A \times B)$ (`MR1234291`). When $\mathcal{I}
\not\subseteq \mathcal{J}$, intersecting with $\mathcal{C}_{\mathcal{I}} \times
(\mathcal{C}_{\mathcal{J}})^\omega$ or $\mathcal{D}_{\mathcal{I}} \times \mathcal{D}_{\mathcal{J}}$
discards elements of $\mathcal{C}_{\mathcal{I}}$ (resp. $\mathcal{D}_{\mathcal{I}}$) unrelated to
every element of the codomain; `VojtasRel` models Vojtáš's explicit domain/range triple as used in
the proofs of Theorem 7.3 and Lemma 8.1 (see `README.md` and `VojtasRelations.lean`).
-/

public section

universe u v

namespace Papers.arxiv_2308_09557

open Filter Function Order Set
open scoped Cardinal Topology

/-! ### 1. Ideal Convergence of Sequences of Reals and Functions (`paper.tex:338-356`) -/

section IdealConvergence

variable {ι : Type*} {X : Type*}

/-- A real sequence `a : ι → ℝ` is $\mathcal{I}$-convergent to `0` (`a_n →^ℐ 0`) if
`{i | |a i| ≥ ε} ∈ I` for every `ε > 0` (`paper.tex:342-343`). -/
def IdealTendstoZero (I : Order.Ideal (Set ι)) (a : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → {i : ι | |a i| ≥ ε} ∈ I

theorem idealTendstoZero_def (I : Order.Ideal (Set ι)) (a : ι → ℝ) :
    IdealTendstoZero I a = ∀ ε : ℝ, 0 < ε → {i : ι | |a i| ≥ ε} ∈ I := by rfl

@[simp, grind =]
theorem idealTendstoZero_iff {I : Order.Ideal (Set ι)} {a : ι → ℝ} :
    IdealTendstoZero I a ↔ ∀ ε : ℝ, 0 < ε → {i : ι | |a i| ≥ ε} ∈ I := by rfl

/-- Constant zero is $\mathcal{I}$-convergent to `0`. -/
theorem idealTendstoZero_zero (I : Order.Ideal (Set ι)) :
    IdealTendstoZero I (0 : ι → ℝ) := by
  intro ε hε
  have hemp : {i : ι | |(0 : ι → ℝ) i| ≥ ε} = ∅ := by
    ext i
    simp only [Pi.zero_apply, abs_zero, ge_iff_le, mem_empty_iff_false, iff_false]
    change ¬ (ε ≤ 0)
    linarith
  rw [hemp]
  exact I.bot_mem

/-- Upward ideal monotonicity of `IdealTendstoZero`. -/
theorem IdealTendstoZero.mono_ideal {I J : Order.Ideal (Set ι)} (hIJ : I ≤ J) {a : ι → ℝ}
    (ha : IdealTendstoZero I a) : IdealTendstoZero J a := by
  intro ε hε
  exact hIJ (ha ε hε)

/-- A sequence of functions `f : ι → X → ℝ` is $\mathcal{I}$-pointwise convergent to `0`
(`f_n →^{ℐ-p} 0`) if `i ↦ f i x` is $\mathcal{I}$-convergent to `0` for every `x : X`
(`paper.tex:346-347`). -/
def TendstoIdealPointwise (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) : Prop :=
  ∀ x : X, IdealTendstoZero I (fun i ↦ f i x)

theorem tendstoIdealPointwise_def (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) :
    TendstoIdealPointwise I f = ∀ x : X, IdealTendstoZero I (fun i ↦ f i x) := by rfl

@[simp, grind =]
theorem tendstoIdealPointwise_iff {I : Order.Ideal (Set ι)} {f : ι → X → ℝ} :
    TendstoIdealPointwise I f ↔ ∀ x : X, ∀ ε : ℝ, 0 < ε → {i : ι | |f i x| ≥ ε} ∈ I := by rfl

/-- Restriction of a function sequence `f : ι → X → ℝ` to a subset `S : Set X`. -/
def seqRestrict (f : ι → X → ℝ) (S : Set X) : ι → S → ℝ :=
  fun i x ↦ f i x.1

@[simp, grind =]
theorem seqRestrict_apply (f : ι → X → ℝ) (S : Set X) (i : ι) (x : S) :
    seqRestrict f S i x = f i x.1 := by rfl

/-- Restriction preserves `TendstoIdealPointwise`. -/
theorem TendstoIdealPointwise.restrict {I : Order.Ideal (Set ι)} {f : ι → X → ℝ}
    (hf : TendstoIdealPointwise I f) (S : Set X) :
    TendstoIdealPointwise I (seqRestrict f S) := by
  intro x
  exact hf x.1

/-- A sequence of functions `f : ι → X → ℝ` is $\mathcal{I}$-uniformly convergent to `0`
(`f_n →^{ℐ-u} 0`) if `{i | ∃ x : X, |f i x| ≥ ε} ∈ I` for every `ε > 0` (`paper.tex:349-350`). -/
def TendstoIdealUniform (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → {i : ι | ∃ x : X, |f i x| ≥ ε} ∈ I

theorem tendstoIdealUniform_def (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) :
    TendstoIdealUniform I f = ∀ ε : ℝ, 0 < ε → {i : ι | ∃ x : X, |f i x| ≥ ε} ∈ I := by rfl

@[simp, grind =]
theorem tendstoIdealUniform_iff {I : Order.Ideal (Set ι)} {f : ι → X → ℝ} :
    TendstoIdealUniform I f ↔ ∀ ε : ℝ, 0 < ε → {i : ι | ∃ x : X, |f i x| ≥ ε} ∈ I := by rfl

/-- $\mathcal{I}$-uniform convergence of `f` to `0` on a subset `S : Set X`. -/
def TendstoIdealUniformOn (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) (S : Set X) : Prop :=
  TendstoIdealUniform I (seqRestrict f S)

theorem tendstoIdealUniformOn_def (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) (S : Set X) :
    TendstoIdealUniformOn I f S = TendstoIdealUniform I (seqRestrict f S) := by rfl

@[simp, grind =]
theorem tendstoIdealUniformOn_iff {I : Order.Ideal (Set ι)} {f : ι → X → ℝ} {S : Set X} :
    TendstoIdealUniformOn I f S ↔ ∀ ε : ℝ, 0 < ε → {i : ι | ∃ x ∈ S, |f i x| ≥ ε} ∈ I := by
  simp [TendstoIdealUniformOn]

/-- Restriction preserves `TendstoIdealUniform`. -/
theorem TendstoIdealUniform.restrict {I : Order.Ideal (Set ι)} {f : ι → X → ℝ}
    (hf : TendstoIdealUniform I f) (S : Set X) :
    TendstoIdealUniform I (seqRestrict f S) := by
  intro ε hε
  refine I.lower ?_ (hf ε hε)
  rintro i ⟨x, hx⟩
  exact ⟨x.1, hx⟩

/-- A sequence of functions `f : ι → X → ℝ` is $\mathcal{I}$-$\sigma$-uniformly convergent to `0`
(`f_n →^{ℐ-σ-u} 0`) if `X` is covered by a countable family `(Xk k)_{k ∈ ℕ}` on each member of
which `f` converges $\mathcal{I}$-uniformly to `0` (`paper.tex:352-353`). -/
def TendstoIdealSigmaUniform (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) : Prop :=
  ∃ Xk : ℕ → Set X, (⋃ k : ℕ, Xk k) = Set.univ ∧ ∀ k : ℕ, TendstoIdealUniformOn I f (Xk k)

theorem tendstoIdealSigmaUniform_def (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) :
    TendstoIdealSigmaUniform I f =
      ∃ Xk : ℕ → Set X, (⋃ k : ℕ, Xk k) = Set.univ ∧
        ∀ k : ℕ, TendstoIdealUniformOn I f (Xk k) := by rfl

@[simp, grind =]
theorem tendstoIdealSigmaUniform_iff {I : Order.Ideal (Set ι)} {f : ι → X → ℝ} :
    TendstoIdealSigmaUniform I f ↔
      ∃ Xk : ℕ → Set X, (⋃ k : ℕ, Xk k) = Set.univ ∧
        ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → {i : ι | ∃ x ∈ Xk k, |f i x| ≥ ε} ∈ I := by
  simp [TendstoIdealSigmaUniform]

/-- Restriction preserves `TendstoIdealSigmaUniform`. -/
theorem TendstoIdealSigmaUniform.restrict {I : Order.Ideal (Set ι)} {f : ι → X → ℝ}
    (hf : TendstoIdealSigmaUniform I f) (S : Set X) :
    TendstoIdealSigmaUniform I (seqRestrict f S) := by
  obtain ⟨Xk, hcov, hunif⟩ := hf
  refine ⟨fun k ↦ Subtype.val ⁻¹' Xk k, ?_, fun k ↦ ?_⟩
  · ext x
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (hcov ▸ mem_univ x.1)
  · rw [tendstoIdealUniformOn_iff]
    intro ε hε
    refine I.lower ?_ (tendstoIdealUniformOn_iff.mp (hunif k) ε hε)
    rintro i ⟨x, hx, hge⟩
    exact ⟨x.1, hx, hge⟩

/-- A sequence of functions `f : ι → X → ℝ` is $\mathcal{I}$-quasi-normally convergent to `0`
(`f_n →^{ℐ-qn} 0`) if there exists a positive sequence `ε : ι → ℝ` with `ε →^ℐ 0` and
`{i | |f i x| ≥ ε i} ∈ I` for every `x : X` (`paper.tex:354-355`). -/
def TendstoIdealQuasiNormal (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) : Prop :=
  ∃ ε : ι → ℝ, (∀ i : ι, 0 < ε i) ∧ IdealTendstoZero I ε ∧ ∀ x : X, {i : ι | |f i x| ≥ ε i} ∈ I

theorem tendstoIdealQuasiNormal_def (I : Order.Ideal (Set ι)) (f : ι → X → ℝ) :
    TendstoIdealQuasiNormal I f =
      ∃ ε : ι → ℝ, (∀ i : ι, 0 < ε i) ∧ IdealTendstoZero I ε ∧
        ∀ x : X, {i : ι | |f i x| ≥ ε i} ∈ I := by rfl

@[simp, grind =]
theorem tendstoIdealQuasiNormal_iff {I : Order.Ideal (Set ι)} {f : ι → X → ℝ} :
    TendstoIdealQuasiNormal I f ↔
      ∃ ε : ι → ℝ, (∀ i : ι, 0 < ε i) ∧ IdealTendstoZero I ε ∧
        ∀ x : X, {i : ι | |f i x| ≥ ε i} ∈ I := by rfl

/-- Restriction preserves `TendstoIdealQuasiNormal`. -/
theorem TendstoIdealQuasiNormal.restrict {I : Order.Ideal (Set ι)} {f : ι → X → ℝ}
    (hf : TendstoIdealQuasiNormal I f) (S : Set X) :
    TendstoIdealQuasiNormal I (seqRestrict f S) := by
  obtain ⟨ε, hpos, hlim, hdom⟩ := hf
  exact ⟨ε, hpos, hlim, fun x ↦ hdom x.1⟩

end IdealConvergence

/-! ### 2. Classes $(\alpha, \beta)$ and $\mathrm{non}(\alpha, \beta)$ (`paper.tex:369-388`) -/

section DistinguishingClasses

/-- Membership $X \in (\alpha, \beta)$ (`paper.tex:365, 375-377`): `X` is a normal Hausdorff
($T_4$) space and every sequence `(f_i)` of continuous real-valued functions on `X` satisfies
`α f ↔ β f`. -/
def InConvClass {ι : Type*} (X : Type v) [TopologicalSpace X]
    (α β : (ι → X → ℝ) → Prop) : Prop :=
  T4Space X ∧ ∀ f : ι → X → ℝ, (∀ i : ι, Continuous (f i)) → (α f ↔ β f)

theorem inConvClass_def {ι : Type*} (X : Type v) [TopologicalSpace X]
    (α β : (ι → X → ℝ) → Prop) :
    InConvClass X α β =
      (T4Space X ∧ ∀ f : ι → X → ℝ, (∀ i : ι, Continuous (f i)) → (α f ↔ β f)) := by rfl

@[simp, grind =]
theorem inConvClass_iff {ι : Type*} {X : Type v} [TopologicalSpace X]
    {α β : (ι → X → ℝ) → Prop} :
    InConvClass X α β ↔
      T4Space X ∧ ∀ f : ι → X → ℝ, (∀ i : ι, Continuous (f i)) → (α f ↔ β f) := by rfl

/-- Minimal cardinality $\mathrm{non}(\alpha, \beta) \in \mathrm{Card} \cup \{\infty\}$ of a normal
Hausdorff ($T_4$) space distinguishing $\alpha$ and $\beta$ in $\mathcal{C}(X)$
(`paper.tex:379-382, 748`). -/
noncomputable def nonConv {ι : Type*}
    (α β : ∀ {X : Type}, (ι → X → ℝ) → Prop) : WithTop Cardinal.{0} :=
  sInf {(#X : WithTop Cardinal.{0}) |
    (X : Type) (_ : TopologicalSpace X) (_ : T4Space X) (_ : ¬ InConvClass X α β)}

theorem nonConv_def {ι : Type*} (α β : ∀ {X : Type}, (ι → X → ℝ) → Prop) :
    nonConv α β = sInf {(#X : WithTop Cardinal.{0}) |
      (X : Type) (_ : TopologicalSpace X) (_ : T4Space X) (_ : ¬ InConvClass X α β)} := by rfl

/-- Any normal Hausdorff space `X : Type` with `¬ InConvClass X α β` bounds `nonConv α β` above. -/
theorem nonConv_le_of_not_inConvClass {ι : Type*} {α β : ∀ {X : Type}, (ι → X → ℝ) → Prop}
    (X : Type) [TopologicalSpace X] [T4Space X] (hX : ¬ InConvClass X α β) :
    nonConv α β ≤ (#X : WithTop Cardinal.{0}) := by
  exact sInf_le ⟨X, inferInstance, inferInstance, hX, rfl⟩

/-- Homeomorphism invariance of `InConvClass`. -/
theorem InConvClass.congr_homeomorph {ι : Type*} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {αX βX : (ι → X → ℝ) → Prop} {αY βY : (ι → Y → ℝ) → Prop}
    (hα : ∀ g : ι → Y → ℝ, αX (fun i x ↦ g i (e x)) ↔ αY g)
    (hβ : ∀ g : ι → Y → ℝ, βX (fun i x ↦ g i (e x)) ↔ βY g) :
    InConvClass X αX βX ↔ InConvClass Y αY βY := by
  refine ⟨fun ⟨ht4, hfg⟩ ↦ ?_, fun ⟨ht4, hfg⟩ ↦ ?_⟩
  · have : T4Space Y := e.symm.isClosedEmbedding.t4Space
    refine ⟨this, fun g hg ↦ ?_⟩
    rw [← hα g, ← hβ g]
    exact hfg (fun i x ↦ g i (e x)) fun i ↦ (hg i).comp e.continuous
  · have : T4Space X := e.isClosedEmbedding.t4Space
    refine ⟨this, fun f hf ↦ ?_⟩
    let g : ι → Y → ℝ := fun i y ↦ f i (e.symm y)
    have hfeq : (fun i x ↦ g i (e x)) = f := by ext i x; simp [g]
    have hg := hfg g fun i ↦ (hf i).comp e.symm.continuous
    rwa [← hα g, ← hβ g, hfeq] at hg

end DistinguishingClasses

/-! ### 3. Ideal Sequence Families & Combinatorial Cardinals (`paper.tex:750-782`) -/

section CombinatorialCardinals

variable {ι : Type u}

/-- $\widehat{\mathcal{P}}_{\mathcal{I}}$: pairwise disjoint sequences `(A_n)_{n ∈ ℕ}` of members
of `I` (`paper.tex:754`). -/
def hatPI (I : Order.Ideal (Set ι)) : Set (ℕ → Set ι) :=
  {A : ℕ → Set ι | (∀ n : ℕ, A n ∈ I) ∧ Pairwise (Disjoint on A)}

theorem hatPI_def (I : Order.Ideal (Set ι)) :
    hatPI I = {A : ℕ → Set ι | (∀ n : ℕ, A n ∈ I) ∧ Pairwise (Disjoint on A)} := by rfl

@[simp, grind =]
theorem mem_hatPI_iff {I : Order.Ideal (Set ι)} {A : ℕ → Set ι} :
    A ∈ hatPI I ↔ (∀ n : ℕ, A n ∈ I) ∧ Pairwise (Disjoint on A) := by rfl

/-- $\mathcal{P}_{\mathcal{I}}$: partitions `(A_n)_{n ∈ ℕ}` of `Set.univ` into pairwise disjoint
members of `I` (`paper.tex:756`). -/
def partI (I : Order.Ideal (Set ι)) : Set (ℕ → Set ι) :=
  {A : ℕ → Set ι | A ∈ hatPI I ∧ (⋃ n : ℕ, A n) = Set.univ}

theorem partI_def (I : Order.Ideal (Set ι)) :
    partI I = {A : ℕ → Set ι | A ∈ hatPI I ∧ (⋃ n : ℕ, A n) = Set.univ} := by rfl

@[simp, grind =]
theorem mem_partI_iff {I : Order.Ideal (Set ι)} {A : ℕ → Set ι} :
    A ∈ partI I ↔ A ∈ hatPI I ∧ (⋃ n : ℕ, A n) = Set.univ := by rfl

/-- $\mathcal{M}_{\mathcal{I}}$: nondecreasing sequences `(E_k)_{k ∈ ℕ}` of members of `I`
(`paper.tex:758`). -/
def monoI (I : Order.Ideal (Set ι)) : Set (ℕ → Set ι) :=
  {E : ℕ → Set ι | (∀ k : ℕ, E k ∈ I) ∧ ∀ k : ℕ, E k ⊆ E (k + 1)}

theorem monoI_def (I : Order.Ideal (Set ι)) :
    monoI I = {E : ℕ → Set ι | (∀ k : ℕ, E k ∈ I) ∧ ∀ k : ℕ, E k ⊆ E (k + 1)} := by rfl

@[simp, grind =]
theorem mem_monoI_iff {I : Order.Ideal (Set ι)} {E : ℕ → Set ι} :
    E ∈ monoI I ↔ (∀ k : ℕ, E k ∈ I) ∧ ∀ k : ℕ, E k ⊆ E (k + 1) := by rfl

theorem mem_monoI_iff_monotone {I : Order.Ideal (Set ι)} {E : ℕ → Set ι} :
    E ∈ monoI I ↔ (∀ k : ℕ, E k ∈ I) ∧ Monotone E := by
  rw [mem_monoI_iff]
  exact and_congr_right' ⟨monotone_nat_of_le_succ, fun h k ↦ h (Nat.le_succ k)⟩

/-- Staniszewski's cardinal $\mathfrak{b}_s(\mathcal{I}, \mathcal{J}, \mathcal{K})$
(`paper.tex:768-769`). -/
noncomputable def bSubS (I J K : Order.Ideal (Set ι)) : WithTop Cardinal.{u} :=
  sInf {(#ℰ : WithTop Cardinal.{u}) | (ℰ : Set (ℕ → Set ι))
    (_ : ℰ ⊆ hatPI K ∧
      ∀ A ∈ partI J, ∃ E ∈ ℰ, (⋃ n : ℕ, A (n + 1) ∩ ⋃ k ≤ n, E k) ∉ I)}

theorem bSubS_def (I J K : Order.Ideal (Set ι)) :
    bSubS I J K = sInf {(#ℰ : WithTop Cardinal.{u}) | (ℰ : Set (ℕ → Set ι))
      (_ : ℰ ⊆ hatPI K ∧
        ∀ A ∈ partI J, ∃ E ∈ ℰ, (⋃ n : ℕ, A (n + 1) ∩ ⋃ k ≤ n, E k) ∉ I)} := by rfl

/-- Single-ideal shorthand $\mathfrak{b}_s(\mathcal{I}) = \mathfrak{b}_s(\mathcal{I}, \mathcal{I},
\mathcal{I})$ (`paper.tex:779`). -/
noncomputable def bSubSOne (I : Order.Ideal (Set ι)) : WithTop Cardinal.{u} :=
  bSubS I I I

@[simp, grind =]
theorem bSubSOne_def (I : Order.Ideal (Set ι)) : bSubSOne I = bSubS I I I := by rfl

/-- Filipów--Kwela $\sigma$-bounding cardinal $\mathfrak{b}_\sigma(\mathcal{I}, \mathcal{J})$
(`paper.tex:771`). -/
noncomputable def bSigma (I J : Order.Ideal (Set ι)) : WithTop Cardinal.{u} :=
  sInf {(#ℰ : WithTop Cardinal.{u}) | (ℰ : Set (ℕ → Set ι))
    (_ : ℰ ⊆ monoI I ∧ ∀ A ∈ monoI J, ∃ E ∈ ℰ, {n : ℕ | ¬ E n ⊆ A n}.Infinite)}

theorem bSigma_def (I J : Order.Ideal (Set ι)) :
    bSigma I J = sInf {(#ℰ : WithTop Cardinal.{u}) | (ℰ : Set (ℕ → Set ι))
      (_ : ℰ ⊆ monoI I ∧ ∀ A ∈ monoI J, ∃ E ∈ ℰ, {n : ℕ | ¬ E n ⊆ A n}.Infinite)} := by rfl

/-- Single-ideal shorthand $\mathfrak{b}_\sigma(\mathcal{I}) = \mathfrak{b}_\sigma(\mathcal{I},
\mathcal{I})$ (`paper.tex:780`). -/
noncomputable def bSigmaOne (I : Order.Ideal (Set ι)) : WithTop Cardinal.{u} :=
  bSigma I I

@[simp, grind =]
theorem bSigmaOne_def (I : Order.Ideal (Set ι)) : bSigmaOne I = bSigma I I := by rfl

/-- Countable-cover additivity cardinal $\mathrm{add}_\omega(\mathcal{I}, \mathcal{J})$
(`paper.tex:773`). -/
noncomputable def addOmega (I J : Order.Ideal (Set ι)) : WithTop Cardinal.{u} :=
  sInf {(#𝒜 : WithTop Cardinal.{u}) | (𝒜 : Set (Set ι))
    (_ : 𝒜 ⊆ (I : Set (Set ι)) ∧
      ∀ B : ℕ → Set ι, (∀ n : ℕ, B n ∈ J) → ∃ A ∈ 𝒜, ∀ n : ℕ, ¬ A ⊆ B n)}

theorem addOmega_def (I J : Order.Ideal (Set ι)) :
    addOmega I J = sInf {(#𝒜 : WithTop Cardinal.{u}) | (𝒜 : Set (Set ι))
      (_ : 𝒜 ⊆ (I : Set (Set ι)) ∧
        ∀ B : ℕ → Set ι, (∀ n : ℕ, B n ∈ J) → ∃ A ∈ 𝒜, ∀ n : ℕ, ¬ A ⊆ B n)} := by rfl

/-- Single-ideal shorthand $\mathrm{add}_\omega(\mathcal{I}) = \mathrm{add}_\omega(\mathcal{I},
\mathcal{I})$ (`paper.tex:781`). -/
noncomputable def addOmegaOne (I : Order.Ideal (Set ι)) : WithTop Cardinal.{u} :=
  addOmega I I

@[simp, grind =]
theorem addOmegaOne_def (I : Order.Ideal (Set ι)) : addOmegaOne I = addOmega I I := by rfl

end CombinatorialCardinals

/-! ### 4. Vojtáš Binary Relations & Ideal Function Spaces (`paper.tex:1983-2048`) -/

section VojtasRelations

/-- A binary relation in Vojtáš's generalized Galois--Tukey sense (`MR1234291`,
`paper.tex:1986-2019`), carrying explicit domain `dom : Set α`, range `ran : Set β`, and relation
graph `relSet : Set (α × β)`. Use `R.rel x y` (`(x, y) ∈ R.relSet`) for the relation predicate. -/
@[ext]
structure VojtasRel (α : Type u) (β : Type u) where
  /-- Prescribed domain of the binary relation. -/
  dom : Set α
  /-- Prescribed codomain/range of the binary relation. -/
  ran : Set β
  /-- Underlying relation graph as a subset of `α × β`. -/
  relSet : Set (α × β)

/-- Underlying binary relation predicate `R.rel x y ↔ (x, y) ∈ R.relSet`. -/
def VojtasRel.rel {α β : Type u} (R : VojtasRel α β) (x : α) (y : β) : Prop :=
  (x, y) ∈ R.relSet

/-- Membership characterization of `VojtasRel.rel`. -/
theorem VojtasRel.rel_iff {α β : Type u} (R : VojtasRel α β) (x : α) (y : β) :
    R.rel x y ↔ (x, y) ∈ R.relSet := Iff.rfl

/-- Restriction $R \cap (A \times B)$ of a Vojtáš relation `R` to `A ⊆ α` and `B ⊆ β`. -/
def VojtasRel.restrict {α β : Type u} (R : VojtasRel α β) (A : Set α) (B : Set β) :
    VojtasRel α β where
  dom := R.dom ∩ A
  ran := R.ran ∩ B
  relSet := R.relSet

@[simp, grind =]
theorem VojtasRel.restrict_dom {α β : Type u} (R : VojtasRel α β) (A : Set α) (B : Set β) :
    (R.restrict A B).dom = R.dom ∩ A := by rfl

@[simp, grind =]
theorem VojtasRel.restrict_ran {α β : Type u} (R : VojtasRel α β) (A : Set α) (B : Set β) :
    (R.restrict A B).ran = R.ran ∩ B := by rfl

@[simp, grind =]
theorem VojtasRel.restrict_rel {α β : Type u} (R : VojtasRel α β) (A : Set α) (B : Set β)
    (x : α) (y : β) : (R.restrict A B).rel x y ↔ R.rel x y := by rfl

/-- A set `B ⊆ R.dom` is $R$-unbounded if for every `y ∈ R.ran` there is `x ∈ B` with
`¬ R.rel x y` (`paper.tex:1988`). -/
def IsVojtasUnbounded {α β : Type u} (R : VojtasRel α β) (B : Set α) : Prop :=
  B ⊆ R.dom ∧ ∀ y ∈ R.ran, ∃ x ∈ B, ¬ R.rel x y

theorem isVojtasUnbounded_def {α β : Type u} (R : VojtasRel α β) (B : Set α) :
    IsVojtasUnbounded R B = (B ⊆ R.dom ∧ ∀ y ∈ R.ran, ∃ x ∈ B, ¬ R.rel x y) := by rfl

@[simp, grind =]
theorem isVojtasUnbounded_iff {α β : Type u} {R : VojtasRel α β} {B : Set α} :
    IsVojtasUnbounded R B ↔ B ⊆ R.dom ∧ ∀ y ∈ R.ran, ∃ x ∈ B, ¬ R.rel x y := by rfl

/-- A set `X ⊆ R.dom` is $R$-bounded (`¬ IsVojtasUnbounded R X`) if there is `y ∈ R.ran` such that
`R.rel x y` holds for all `x ∈ X` (`paper.tex:2120, 2130, 2139`). -/
def IsVojtasBounded {α β : Type u} (R : VojtasRel α β) (X : Set α) : Prop :=
  X ⊆ R.dom ∧ ∃ y ∈ R.ran, ∀ x ∈ X, R.rel x y

theorem isVojtasBounded_def {α β : Type u} (R : VojtasRel α β) (X : Set α) :
    IsVojtasBounded R X = (X ⊆ R.dom ∧ ∃ y ∈ R.ran, ∀ x ∈ X, R.rel x y) := by rfl

@[simp, grind =]
theorem isVojtasBounded_iff {α β : Type u} {R : VojtasRel α β} {X : Set α} :
    IsVojtasBounded R X ↔ X ⊆ R.dom ∧ ∃ y ∈ R.ran, ∀ x ∈ X, R.rel x y := by rfl

/-- On subsets `X ⊆ R.dom`, `IsVojtasBounded R X` is the exact negation of
`IsVojtasUnbounded R X`. -/
theorem isVojtasBounded_iff_not_isVojtasUnbounded {α β : Type u} {R : VojtasRel α β} {X : Set α}
    (hX : X ⊆ R.dom) : IsVojtasBounded R X ↔ ¬ IsVojtasUnbounded R X := by
  simp only [isVojtasBounded_iff, isVojtasUnbounded_iff, hX, true_and]
  push Not
  rfl

/-- Vojtáš bounding number $\mathfrak{b}(R) = \min \{|B| \mid B \text{ is } R\text{-unbounded}\}$
in `WithTop Cardinal.{u}` (`paper.tex:1990`). -/
noncomputable def vojtasB {α β : Type u} (R : VojtasRel α β) : WithTop Cardinal.{u} :=
  sInf {(#B : WithTop Cardinal.{u}) | (B : Set α) (_ : IsVojtasUnbounded R B)}

theorem vojtasB_def {α β : Type u} (R : VojtasRel α β) :
    vojtasB R = sInf {(#B : WithTop Cardinal.{u}) | (B : Set α) (_ : IsVojtasUnbounded R B)} := by
  rfl

/-- The binary relation $\succeq$ on `ι → ℕ` (`paper.tex:2000-2001`):
`x ⪰ y ↔ {m : ℕ | ∃ i : ι, x i ≤ m ∧ m < y i}.Finite`. -/
def succeqPred {ι : Type u} (x y : ι → ℕ) : Prop :=
  {m : ℕ | ∃ i : ι, x i ≤ m ∧ m < y i}.Finite

@[simp, grind =]
theorem succeqPred_iff {ι : Type u} {x y : ι → ℕ} :
    succeqPred x y ↔ {m : ℕ | ∃ i : ι, x i ≤ m ∧ m < y i}.Finite := by rfl

/-- Full Vojtáš relation $\succeq$ with `dom = ran = Set.univ` on `ι → ℕ` (`paper.tex:2000`). -/
def succeqRel (ι : Type u) : VojtasRel (ι → ℕ) (ι → ℕ) where
  dom := Set.univ
  ran := Set.univ
  relSet := {p | succeqPred p.1 p.2}

@[simp, grind =]
theorem succeqRel_dom (ι : Type u) : (succeqRel ι).dom = Set.univ := by rfl

@[simp, grind =]
theorem succeqRel_ran (ι : Type u) : (succeqRel ι).ran = Set.univ := by rfl

@[simp, grind =]
theorem succeqRel_rel {ι : Type u} (x y : ι → ℕ) :
    (succeqRel ι).rel x y ↔ succeqPred x y := by rfl

/-- The binary relation $\le^\omega$ from `ι → Bool` to `ℕ → (ι → Bool)` (`paper.tex:2004-2007`):
`x ≤^ω y ↔ ∃ k : ℕ, ∀ i : ι, x i ≤ y k i`. -/
def leOmegaRel (ι : Type u) : VojtasRel (ι → Bool) (ℕ → ι → Bool) where
  dom := Set.univ
  ran := Set.univ
  relSet := {p | ∃ k : ℕ, ∀ i : ι, p.1 i ≤ p.2 k i}

@[simp, grind =]
theorem leOmegaRel_dom (ι : Type u) : (leOmegaRel ι).dom = Set.univ := by rfl

@[simp, grind =]
theorem leOmegaRel_ran (ι : Type u) : (leOmegaRel ι).ran = Set.univ := by rfl

@[simp, grind =]
theorem leOmegaRel_rel {ι : Type u} (x : ι → Bool) (y : ℕ → ι → Bool) :
    (leOmegaRel ι).rel x y ↔ ∃ k : ℕ, ∀ i : ι, x i ≤ y k i := by rfl

/-- The binary relation $\le_{\mathcal{I}}$ on `ι → ℕ` (`paper.tex:2011-2013`):
`x ≤_I y ↔ {i | x i > y i} ∈ I`. -/
def leIdealRel {ι : Type u} (I : Order.Ideal (Set ι)) : VojtasRel (ι → ℕ) (ι → ℕ) where
  dom := Set.univ
  ran := Set.univ
  relSet := {p | {i : ι | p.2 i < p.1 i} ∈ I}

@[simp, grind =]
theorem leIdealRel_dom {ι : Type u} (I : Order.Ideal (Set ι)) :
    (leIdealRel I).dom = Set.univ := by rfl

@[simp, grind =]
theorem leIdealRel_ran {ι : Type u} (I : Order.Ideal (Set ι)) :
    (leIdealRel I).ran = Set.univ := by rfl

@[simp, grind =]
theorem leIdealRel_rel {ι : Type u} (I : Order.Ideal (Set ι)) (x y : ι → ℕ) :
    (leIdealRel I).rel x y ↔ {i : ι | y i < x i} ∈ I := by rfl

/-- The binary relation $<_{\mathcal{I}}$ on `ι → ℕ` (`paper.tex:2014`):
`x <_I y ↔ {i | x i ≥ y i} ∈ I`. -/
def ltIdealRel {ι : Type u} (I : Order.Ideal (Set ι)) : VojtasRel (ι → ℕ) (ι → ℕ) where
  dom := Set.univ
  ran := Set.univ
  relSet := {p | {i : ι | p.2 i ≤ p.1 i} ∈ I}

@[simp, grind =]
theorem ltIdealRel_dom {ι : Type u} (I : Order.Ideal (Set ι)) :
    (ltIdealRel I).dom = Set.univ := by rfl

@[simp, grind =]
theorem ltIdealRel_ran {ι : Type u} (I : Order.Ideal (Set ι)) :
    (ltIdealRel I).ran = Set.univ := by rfl

@[simp, grind =]
theorem ltIdealRel_rel {ι : Type u} (I : Order.Ideal (Set ι)) (x y : ι → ℕ) :
    (ltIdealRel I).rel x y ↔ {i : ι | y i ≤ x i} ∈ I := by rfl

/-- The binary relation $\ge_{\mathcal{I}}$ on `ι → ℕ` (`paper.tex:2014, 2254-2270`):
`x ≥_I y ↔ {i | x i < y i} ∈ I`. -/
def geIdealRel {ι : Type u} (I : Order.Ideal (Set ι)) : VojtasRel (ι → ℕ) (ι → ℕ) where
  dom := Set.univ
  ran := Set.univ
  relSet := {p | {i : ι | p.1 i < p.2 i} ∈ I}

@[simp, grind =]
theorem geIdealRel_dom {ι : Type u} (I : Order.Ideal (Set ι)) :
    (geIdealRel I).dom = Set.univ := by rfl

@[simp, grind =]
theorem geIdealRel_ran {ι : Type u} (I : Order.Ideal (Set ι)) :
    (geIdealRel I).ran = Set.univ := by rfl

@[simp, grind =]
theorem geIdealRel_rel {ι : Type u} (I : Order.Ideal (Set ι)) (x y : ι → ℕ) :
    (geIdealRel I).rel x y ↔ {i : ι | x i < y i} ∈ I := by rfl

/-- The binary relation $>_{\mathcal{I}}$ on `ι → ℕ` (`paper.tex:2014`):
`x >_I y ↔ {i | x i ≤ y i} ∈ I`. -/
def gtIdealRel {ι : Type u} (I : Order.Ideal (Set ι)) : VojtasRel (ι → ℕ) (ι → ℕ) where
  dom := Set.univ
  ran := Set.univ
  relSet := {p | {i : ι | p.1 i ≤ p.2 i} ∈ I}

@[simp, grind =]
theorem gtIdealRel_dom {ι : Type u} (I : Order.Ideal (Set ι)) :
    (gtIdealRel I).dom = Set.univ := by rfl

@[simp, grind =]
theorem gtIdealRel_ran {ι : Type u} (I : Order.Ideal (Set ι)) :
    (gtIdealRel I).ran = Set.univ := by rfl

@[simp, grind =]
theorem gtIdealRel_rel {ι : Type u} (I : Order.Ideal (Set ι)) (x y : ι → ℕ) :
    (gtIdealRel I).rel x y ↔ {i : ι | x i ≤ y i} ∈ I := by rfl

/-- $\mathcal{C}_{\mathcal{I}} = \{x \in 2^\iota \mid x^{-1}(\{\mathrm{true}\}) \in \mathcal{I}\}$
(`paper.tex:2041`). -/
def cSet {ι : Type u} (I : Order.Ideal (Set ι)) : Set (ι → Bool) :=
  {x : ι → Bool | {i : ι | x i = true} ∈ I}

theorem cSet_def {ι : Type u} (I : Order.Ideal (Set ι)) :
    cSet I = {x : ι → Bool | {i : ι | x i = true} ∈ I} := by rfl

@[simp, grind =]
theorem mem_cSet_iff {ι : Type u} {I : Order.Ideal (Set ι)} {x : ι → Bool} :
    x ∈ cSet I ↔ {i : ι | x i = true} ∈ I := by rfl

/-- Sequence space $(\mathcal{C}_{\mathcal{I}})^\omega \subseteq \mathbb{N} \to (\iota \to
\mathrm{Bool})$ (`paper.tex:2061`). -/
def cSetSeq {ι : Type u} (I : Order.Ideal (Set ι)) : Set (ℕ → ι → Bool) :=
  {y : ℕ → ι → Bool | ∀ k : ℕ, y k ∈ cSet I}

@[simp, grind =]
theorem mem_cSetSeq_iff {ι : Type u} {I : Order.Ideal (Set ι)} {y : ℕ → ι → Bool} :
    y ∈ cSetSeq I ↔ ∀ k : ℕ, y k ∈ cSet I := by rfl

/-- $\mathcal{D}_{\mathcal{I}} = \{x \in \mathbb{N}^\iota \mid \forall n \in \mathbb{N},\,
x^{-1}(\{n\}) \in \mathcal{I}\}$ (`paper.tex:2043-2045`). -/
def dSet {ι : Type u} (I : Order.Ideal (Set ι)) : Set (ι → ℕ) :=
  {x : ι → ℕ | ∀ n : ℕ, x ⁻¹' {n} ∈ I}

theorem dSet_def {ι : Type u} (I : Order.Ideal (Set ι)) :
    dSet I = {x : ι → ℕ | ∀ n : ℕ, x ⁻¹' {n} ∈ I} := by rfl

@[simp, grind =]
theorem mem_dSet_iff {ι : Type u} {I : Order.Ideal (Set ι)} {x : ι → ℕ} :
    x ∈ dSet I ↔ ∀ n : ℕ, x ⁻¹' {n} ∈ I := by rfl

/-- Sublevel characterization of `dSet I`: `x ∈ dSet I` iff `{i | x i ≤ k} ∈ I` for every `k`. -/
theorem mem_dSet_iff_sublevel {ι : Type u} {I : Order.Ideal (Set ι)} {x : ι → ℕ} :
    x ∈ dSet I ↔ ∀ k : ℕ, {i : ι | x i ≤ k} ∈ I := by
  rw [mem_dSet_iff]
  refine ⟨fun hx k ↦ ?_, fun hx n ↦ I.lower (fun _ h ↦ ?_) (hx n)⟩
  · induction k with
    | zero =>
      have heq : {i : ι | x i ≤ 0} = x ⁻¹' {0} := by
        ext i; simp only [mem_preimage, mem_singleton_iff]; change x i ≤ 0 ↔ x i = 0; omega
      rw [heq]
      exact hx 0
    | succ k ih =>
      have heq : {i : ι | x i ≤ k + 1} = {i : ι | x i ≤ k} ∪ x ⁻¹' {k + 1} := by
        ext i
        simp only [mem_union, mem_preimage, mem_singleton_iff]
        change x i ≤ k + 1 ↔ x i ≤ k ∨ x i = k + 1
        omega
      rw [heq]
      exact I.sup_mem ih (hx (k + 1))
  · simp only [mem_preimage, mem_singleton_iff] at h
    change x _ ≤ n
    omega

end VojtasRelations

end Papers.arxiv_2308_09557
