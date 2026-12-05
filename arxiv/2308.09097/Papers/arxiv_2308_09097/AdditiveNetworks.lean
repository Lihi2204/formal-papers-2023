module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Amorim, Miriam Manoel, "Synchrony
   patterns in Laplacian networks", arXiv:2308.09097, https://arxiv.org/abs/2308.09097, DOI:
   https://doi.org/10.1007/s40687-024-00428-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PoincareGradient
public import Papers.arxiv_2308_09097.Defs
public import Papers.arxiv_2308_09097.LaplacianMaps

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive Laplacian Networks (Section 4.3)

Formalization of Subsection 4.3 of Tiago Amorim and Miriam Manoel, *Synchrony patterns in Laplacian
networks* (`arXiv:2308.09097`, `Laplacian_network.tex`,
lines 497–565), proved under standard Lean axioms.

## Main declarations

- **Additive structure and coupling rule**: `CoupledCellNetwork.HasAdditiveStructure`,
  `CoupledCellNetwork.hasAdditiveStructure_iff_exists_pairwise`,
  `isAdmissible_of_inputEquiv_edgeRel_sum`.
- **Main characterizations**: `isLaplacianMap_and_hasAdditiveStructure_iff`,
  `isLaplacianMap_and_hasAdditiveStructure_iff_neg_gradient`.
- **Edge-type coupling-rule sharpness witness**: `path3Network`, `path3QuadraticMap`,
  `not_odd_without_couplingRule_witness`.
- **Six-cell nonhomogeneous example and errata witness**: `example413Printed`,
  `example413_printed_not_isLaplacianMap`, `example413Network`, `isBidirected_example413Network`,
  `example413Network_inputEquivRel_iff`, `not_isHomogeneous_example413Network`, `example413Map`,
  `isAdmissible_example413Map`, `isLaplacianMap_and_hasAdditiveStructure_example413Map`,
  `isLaplacianNetwork_example413Map`.

## Source correspondence

- `Laplacian_network.tex`, Subsection 4.3
  (`\label{subseq:additive structure}`, lines 497–565):
  - Eqs. `(4.8)`–`(4.9)` (`\label{eq:additive}`, lines 500–506):
    `CoupledCellNetwork.HasAdditiveStructure`,
    `CoupledCellNetwork.hasAdditiveStructure_iff_exists_pairwise`,
    `not_odd_without_couplingRule_witness`.
  - Theorem 4.11 (`\label{teo2}`, eq. `(4.12)` `\label{eq3}`,
    lines 526–531): `isLaplacianMap_and_hasAdditiveStructure_iff`.
  - Corollary 4.12 (`\label{coroadd}`, lines 535–540):
    `isLaplacianMap_and_hasAdditiveStructure_iff_neg_gradient`.
  - Example 4.13 (`\label{fig:example}`, lines 542–564): `example413Printed`,
    `example413_printed_not_isLaplacianMap`, `example413Network`, `example413Map`,
    `isLaplacianMap_and_hasAdditiveStructure_example413Map`.

## Formalization Notes

In Example 4.13 (`arXiv:2308.09097`, line 559), the printed fourth component writes
`f_4(x) = κ + θ(x_4 - x_2) + θ(x_4 - x_3) + φ(x_4 - x_5)`, transposing the edge types on `{3, 4}`
and `{4, 5}` relative to `f_3(x) = ℓ + φ(x_3 - x_2) + φ(x_3 - x_4)` (line 558) and
`f_5(x) = κ + θ(x_5 - x_1) + θ(x_5 - x_4) + φ(x_5 - x_6)` (line 560). For odd `C^1` couplings
`θ(t) = t` and `φ(t) = 2t`, the Jacobian at `0` has `(3, 4)` entry `-2` and `(4, 3)` entry `-1`,
so the printed map is not symmetric and not in `LS(ℝ^6)` (`example413_printed_not_isLaplacianMap`).
Restoring `f_4(x) = κ + θ(x_4 - x_2) + θ(x_4 - x_5) + φ(x_4 - x_3)` yields the two-color
bidirected network `example413Network` with input classes `{1, 2, 4, 5}` and `{3, 6}` (line 542)
and an admissible additive Laplacian map (`isLaplacianMap_and_hasAdditiveStructure_example413Map`);
see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09097

section AdditiveStructure

namespace CoupledCellNetwork

/-- A map `f : (C → ℝ) → (C → ℝ)` has additive input structure with respect to a coupled cell
network `G` if there exist cell constants `c₀ : C → ℝ` and $C^1$ pairwise coupling functions
`Φ : Quotient G.edgeRel → ℝ × ℝ → ℝ` depending only on the edge-equivalence class such that each
component `f x c` is `c₀ c` plus the sum of `Φ ⟦e⟧ (x c, x (tail e))` over `e ∈ I(c)`. -/
def HasAdditiveStructure {C : Type*} [Fintype C] (G : CoupledCellNetwork C)
    (f : (C → ℝ) → (C → ℝ)) : Prop :=
  let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
  ∃ (c₀ : C → ℝ) (Φ : Quotient G.edgeRel → ℝ × ℝ → ℝ),
    (∀ ξ, ContDiff ℝ 1 (Φ ξ)) ∧
    ∀ (x : C → ℝ) (c : C),
      f x c = c₀ c + ∑ e : G.InputSet c, Φ (Quotient.mk G.edgeRel e.1) (x c, x e.1.1.1)

theorem hasAdditiveStructure_def {C : Type*} [Fintype C] (G : CoupledCellNetwork C)
    (f : (C → ℝ) → (C → ℝ)) :
    G.HasAdditiveStructure f ↔
      let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
      ∃ (c₀ : C → ℝ) (Φ : Quotient G.edgeRel → ℝ × ℝ → ℝ),
        (∀ ξ, ContDiff ℝ 1 (Φ ξ)) ∧
        ∀ (x : C → ℝ) (c : C),
          f x c = c₀ c + ∑ e : G.InputSet c, Φ (Quotient.mk G.edgeRel e.1) (x c, x e.1.1.1) :=
  Iff.rfl

@[simp, grind =]
theorem hasAdditiveStructure_iff {C : Type*} [Fintype C] (G : CoupledCellNetwork C)
    (f : (C → ℝ) → (C → ℝ)) :
    G.HasAdditiveStructure f ↔
      let _ : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
      ∃ (c₀ : C → ℝ) (Φ : Quotient G.edgeRel → ℝ × ℝ → ℝ),
        (∀ ξ, ContDiff ℝ 1 (Φ ξ)) ∧
        ∀ (x : C → ℝ) (c : C),
          f x c = c₀ c + ∑ e : G.InputSet c, Φ (Quotient.mk G.edgeRel e.1) (x c, x e.1.1.1) :=
  Iff.rfl

/-- Equivalence between `G.HasAdditiveStructure f` and a pairwise coupling decomposition
`f_c(x) = c₀(c) + ∑_{d ≠ c} φ_{cd}(x_c, x_d)` supported on incoming edges `(d, c)` and invariant
under edge equivalence `(a, b) ~_E (c, d) → φ_{ba} = φ_{dc}`. -/
theorem hasAdditiveStructure_iff_exists_pairwise {C : Type*} [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) (f : (C → ℝ) → (C → ℝ)) :
    G.HasAdditiveStructure f ↔
      ∃ (c₀ : C → ℝ) (φ : C → C → ℝ × ℝ → ℝ),
        (∀ c d, ContDiff ℝ 1 (φ c d)) ∧
        (∀ c d, ¬ G.edge d c → ∀ p, φ c d p = 0) ∧
        (∀ {a b c d : C} (hab : G.edge a b) (hcd : G.edge c d),
          G.edgeRel.r ⟨(a, b), hab⟩ ⟨(c, d), hcd⟩ → φ b a = φ d c) ∧
        ∀ (x : C → ℝ) (c : C),
          f x c = c₀ c + ∑ d ∈ Finset.univ.filter (· ≠ c), φ c d (x c, x d) := by
  classical
  let instIn : ∀ c, Fintype (G.InputSet c) := fun _ ↦ Fintype.ofFinite _
  constructor
  · rintro ⟨c₀, Φ, hΦ, hf⟩
    let φ : C → C → ℝ × ℝ → ℝ := fun c d ↦
      if h : G.edge d c then Φ (Quotient.mk G.edgeRel ⟨(d, c), h⟩) else 0
    refine ⟨c₀, φ, fun c d ↦ ?_, fun c d hnot p ↦ by simp [φ, hnot],
      fun {a b c d} hab hcd hrel ↦ ?_, fun x c ↦ ?_⟩
    · by_cases h : G.edge d c
      · simpa [φ, h] using hΦ (Quotient.mk G.edgeRel ⟨(d, c), h⟩)
      · have hzero : φ c d = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp [φ, h]
        rw [hzero]; exact contDiff_const
    · simp only [φ, hab, hcd, ↓reduceDIte, Quotient.sound hrel]
    · rw [hf x c]; congr 1
      have h1 : (@Finset.sum (G.InputSet c) ℝ _ (@Finset.univ (G.InputSet c) (instIn c))
          (fun e ↦ Φ (Quotient.mk G.edgeRel e.1) (x c, x e.1.1.1))) =
          ∑ d : {d : C // G.edge d c}, φ c d.1 (x c, x d.1) := by
        let _ : ∀ c, Fintype (G.InputSet c) := instIn
        refine Fintype.sum_equiv (G.inputSetEquiv c) _ _ fun e ↦ ?_
        have hd : G.edge e.1.1.1 c := (G.inputSetEquiv c e).2
        have heq : (⟨(e.1.1.1, c), hd⟩ : G.Edge) = e.1 := by
          rcases e with ⟨⟨⟨u, v⟩, huv⟩, rfl⟩; rfl
        have hφ_eval : Φ (Quotient.mk G.edgeRel e.1) (x c, x e.1.1.1) =
            φ c ((G.inputSetEquiv c e).1) (x c, x ((G.inputSetEquiv c e).1)) := by
          change Φ (Quotient.mk G.edgeRel e.1) (x c, x e.1.1.1) =
            (if h : G.edge e.1.1.1 c then Φ (Quotient.mk G.edgeRel ⟨(e.1.1.1, c), h⟩) else 0)
              (x c, x e.1.1.1)
          simp only [hd, ↓reduceDIte, heq]
        exact hφ_eval
      have h2 : (∑ d : {d : C // G.edge d c}, φ c d.1 (x c, x d.1)) =
          ∑ d ∈ Finset.univ.filter (G.edge · c), φ c d (x c, x d) :=
        (Finset.sum_subtype (Finset.univ.filter (G.edge · c)) (by simp)
          (fun d ↦ φ c d (x c, x d))).symm
      have h3 : (∑ d ∈ Finset.univ.filter (G.edge · c), φ c d (x c, x d)) =
          ∑ d ∈ Finset.univ.filter (· ≠ c), φ c d (x c, x d) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        by_cases hd : G.edge d c
        · have hne : d ≠ c := fun h ↦ G.loopless c (h ▸ hd)
          simp [hd, hne]
        · simp [φ, hd]
      exact h1.trans (h2.trans h3)
  · rintro ⟨c₀, φ, hφ, hsupp, hrel, hf⟩
    let Φ : Quotient G.edgeRel → ℝ × ℝ → ℝ :=
      Quotient.lift (fun e : G.Edge ↦ φ e.1.2 e.1.1) fun e₁ e₂ h ↦ hrel e₁.2 e₂.2 h
    refine ⟨c₀, Φ, fun ξ ↦ ?_, fun x c ↦ ?_⟩
    · refine Quotient.inductionOn ξ fun e ↦ ?_
      exact hφ e.1.2 e.1.1
    · rw [hf x c]; congr 1
      have h1 : (∑ d ∈ Finset.univ.filter (· ≠ c), φ c d (x c, x d)) =
          ∑ d ∈ Finset.univ.filter (G.edge · c), φ c d (x c, x d) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        by_cases hd : G.edge d c
        · have hne : d ≠ c := fun h ↦ G.loopless c (h ▸ hd)
          simp [hd, hne]
        · simp [hd, hsupp c d hd]
      have h2 : (∑ d ∈ Finset.univ.filter (G.edge · c), φ c d (x c, x d)) =
          ∑ d : {d : C // G.edge d c}, φ c d.1 (x c, x d.1) :=
        Finset.sum_subtype (Finset.univ.filter (G.edge · c)) (by simp) (fun d ↦ φ c d (x c, x d))
      have h3 : (∑ d : {d : C // G.edge d c}, φ c d.1 (x c, x d.1)) =
          @Finset.sum (G.InputSet c) ℝ _ (@Finset.univ (G.InputSet c) (instIn c))
            (fun e ↦ Φ (Quotient.mk G.edgeRel e.1) (x c, x e.1.1.1)) := by
        let _ : ∀ c, Fintype (G.InputSet c) := instIn
        refine Fintype.sum_equiv (G.inputSetEquiv c).symm _ _ fun d ↦ ?_
        rcases d with ⟨u, hu⟩
        change φ c u (x c, x u) =
          Φ (Quotient.mk G.edgeRel ((G.inputSetEquiv c).symm ⟨u, hu⟩).1)
            (x c, x ((G.inputSetEquiv c).symm ⟨u, hu⟩).1.1.1)
        rfl
      exact h1.trans (h2.trans h3)

end CoupledCellNetwork

/-- Any map of the difference-coupling form
`f x c = k ⟦c⟧ + ∑ e : G.InputSet c, φ ⟦e.1⟧ (x e.1.1.1 - x c)` is `G`-admissible. -/
theorem isAdmissible_of_inputEquiv_edgeRel_sum {C : Type*}
    (G : CoupledCellNetwork C) [∀ c, Fintype (G.InputSet c)] (k : Quotient G.inputEquivRel → ℝ)
    (φ : Quotient G.edgeRel → ℝ → ℝ) {f : (C → ℝ) → (C → ℝ)}
    (hf : ∀ (x : C → ℝ) (c : C),
      f x c = k (Quotient.mk G.inputEquivRel c) +
        ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c)) :
    G.IsAdmissible f := by
  refine ⟨fun c x y hc hin ↦ ?_, fun c d β x y hcd hin ↦ ?_⟩
  · rw [hf x c, hf y c]; congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hin e, hc]
  · rw [hf x c, hf y d]
    have hk : Quotient.mk G.inputEquivRel c = Quotient.mk G.inputEquivRel d :=
      Quotient.sound ⟨β⟩
    rw [hk]; congr 1
    exact Fintype.sum_equiv β.toEquiv _ _ fun e ↦ by
      have he : Quotient.mk G.edgeRel e.1 = Quotient.mk G.edgeRel (β e).1 :=
        Quotient.sound (G.edgeRel.iseqv.symm (β.rel_edge e))
      rw [he, hin e, hcd]

private lemma inputSet_eq_iff_tail_eq {C : Type*} {G : CoupledCellNetwork C} {c : C}
    (e₁ e₂ : G.InputSet c) : e₁ = e₂ ↔ e₁.1.1.1 = e₂.1.1.1 := by
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  apply Subtype.ext; apply CoupledCellNetwork.Edge.ext
  · exact h
  · change e₁.1.1.2 = e₂.1.1.2; rw [e₁.2, e₂.2]

private lemma deriv_even_of_odd {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (hodd : ∀ u, ψ (-u) = -ψ u) (u : ℝ) : deriv ψ (-u) = deriv ψ u := by
  have h1 : HasDerivAt (fun s ↦ ψ (-s)) (deriv ψ (-u) * (-1)) u :=
    (hψ (-u)).hasDerivAt.comp u (hasDerivAt_id u).neg
  have h2 : HasDerivAt (fun s ↦ -ψ s) (-deriv ψ u) u := (hψ u).hasDerivAt.neg
  have heq : (fun s ↦ ψ (-s)) = fun s ↦ -ψ s := funext hodd
  rw [heq] at h1
  linarith [h1.unique h2]

private lemma deriv_odd_of_even {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    (heven : ∀ u, ψ (-u) = ψ u) (u : ℝ) : deriv ψ (-u) = -deriv ψ u := by
  have h1 : HasDerivAt (fun s ↦ ψ (-s)) (deriv ψ (-u) * (-1)) u :=
    (hψ (-u)).hasDerivAt.comp u (hasDerivAt_id u).neg
  have h2 : HasDerivAt ψ (deriv ψ u) u := (hψ u).hasDerivAt
  have heq : (fun s ↦ ψ (-s)) = ψ := funext heven
  rw [heq] at h1
  linarith [h1.unique h2]

private lemma hasFDerivAt_diff_sum {C : Type*} [Finite C] (G : CoupledCellNetwork C)
    [∀ c, Fintype (G.InputSet c)]
    (c₀ : C → ℝ) (φ : Quotient G.edgeRel → ℝ → ℝ) (hφ : ∀ ξ, Differentiable ℝ (φ ξ))
    (x : C → ℝ) (c : C) :
    let _ : Fintype C := Fintype.ofFinite C
    HasFDerivAt
      (fun y : C → ℝ ↦ c₀ c + ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (y e.1.1.1 - y c))
      (∑ e : G.InputSet c,
        deriv (φ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.1.1.1 -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) c)) x := by
  let _ : Fintype C := Fintype.ofFinite C
  have hsum : HasFDerivAt
      (fun y : C → ℝ ↦ ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (y e.1.1.1 - y c))
      (∑ e : G.InputSet c,
        deriv (φ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.1.1.1 -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) c)) x := by
    have hterm : ∀ e : G.InputSet c,
        HasFDerivAt (fun y : C → ℝ ↦ φ (Quotient.mk G.edgeRel e.1) (y e.1.1.1 - y c))
          (deriv (φ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.1.1.1 -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) c)) x := fun e ↦ by
      let L : (C → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.1.1.1 -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) c
      have hlin : HasFDerivAt (fun y : C → ℝ ↦ y e.1.1.1 - y c) L x :=
        L.hasFDerivAt (x := x)
      exact (hφ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c)).hasDerivAt.comp_hasFDerivAt x hlin
    exact HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun e (y : C → ℝ) ↦ φ (Quotient.mk G.edgeRel e.1) (y e.1.1.1 - y c))
      (A' := fun e ↦ deriv (φ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.1.1.1 -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) c))
      fun e _ ↦ hterm e
  exact ((hasFDerivAt_const (c₀ c) x).add hsum).congr_fderiv (zero_add _)

private lemma jacobianMatrix_diff_sum_offDiag {C : Type*} [Finite C] [DecidableEq C]
    {G : CoupledCellNetwork C} [∀ c, Fintype (G.InputSet c)]
    [DecidableRel G.edge]
    {c₀ : C → ℝ} {φ : Quotient G.edgeRel → ℝ → ℝ}
    {f : (C → ℝ) → (C → ℝ)} (hφ : ∀ ξ, Differentiable ℝ (φ ξ))
    (hf : ∀ (x : C → ℝ) (c : C),
      f x c = c₀ c + ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c))
    (x : C → ℝ) {c d : C} (hne : d ≠ c) :
    jacobianMatrix f x c d =
      if h : G.edge d c then
        deriv (φ (Quotient.mk G.edgeRel ⟨(d, c), h⟩)) (x d - x c)
      else 0 := by
  let _ : Fintype C := Fintype.ofFinite C
  have hfn : (fun y : C → ℝ ↦ f y c) =
      fun y ↦ c₀ c + ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (y e.1.1.1 - y c) :=
    funext fun y ↦ hf y c
  have hdf := (hasFDerivAt_diff_sum G c₀ φ hφ x c).fderiv
  rw [jacobianMatrix_apply, hfn, hdf]
  simp only [sum_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_eq_of_ne hne.symm, sub_zero]
  by_cases h : G.edge d c
  · simp only [h, ↓reduceDIte]
    let e₀ : G.InputSet c := ⟨⟨(d, c), h⟩, rfl⟩
    rw [Finset.sum_eq_single e₀]
    · simp [e₀]
    · intro e _ he
      have hne_e : e.1.1.1 ≠ d := fun ht ↦ he ((inputSet_eq_iff_tail_eq e e₀).mpr ht)
      simp [Pi.single_eq_of_ne hne_e]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ e₀))
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hedge : G.edge e.1.1.1 c := (G.inputSetEquiv c e).2
    have hne_e : e.1.1.1 ≠ d := fun ht ↦ h (ht ▸ hedge)
    simp [Pi.single_eq_of_ne hne_e]

/-- Characterization of admissible Laplacian maps with additive structure on a bidirected coupled
cell network: `f` is a Laplacian map with `G`-additive structure if and only if each component
`f_c(x)` has the form `k_{[c]} + ∑_{e ∈ I(c)} φ_{[e]}(x_{tail(e)} - x_c)` for constants `k`
depending only on the input-equivalence class and odd $C^1$ functions `φ` depending only on the
edge-equivalence class. -/
theorem isLaplacianMap_and_hasAdditiveStructure_iff
    {C : Type*} [Fintype C] [DecidableEq C] {G : CoupledCellNetwork C}
    (hbi : G.IsBidirected) {f : (C → ℝ) → (C → ℝ)} (hf_adm : G.IsAdmissible f) :
    IsLaplacianMap f ∧ G.HasAdditiveStructure f ↔
      ∃ (k : Quotient G.inputEquivRel → ℝ) (φ : Quotient G.edgeRel → ℝ → ℝ),
        (∀ ξ, ContDiff ℝ 1 (φ ξ)) ∧
        (∀ ξ u, φ ξ (-u) = -φ ξ u) ∧
        ∀ (x : C → ℝ) (c : C),
          let _ : Fintype (G.InputSet c) := Fintype.ofFinite _
          f x c = k (Quotient.mk G.inputEquivRel c) +
            ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) := by
  classical
  let _ : ∀ c, Fintype (G.InputSet c) := fun c ↦ Fintype.ofFinite _
  constructor
  · rintro ⟨hlap, c₀, Φ, hΦ, hf_eq⟩
    have hconst_shift : ∀ (t : ℝ) (c : C),
        c₀ c + ∑ e : G.InputSet c, Φ (Quotient.mk G.edgeRel e.1) (t, t) = f 0 c := fun t c ↦ by
      have h1 := congrFun (hlap.apply_add_const 0 t) c
      simp only [zero_add] at h1
      rw [← h1, hf_eq]
    have hedge_shift : ∀ (e₀ : G.Edge) (t s : ℝ),
        Φ (Quotient.mk G.edgeRel e₀) (t, t + s) - Φ (Quotient.mk G.edgeRel e₀) (t, t) =
          Φ (Quotient.mk G.edgeRel e₀) (0, s) - Φ (Quotient.mk G.edgeRel e₀) (0, 0) := by
      intro e₀ t s
      let c : C := e₀.1.2
      let d₀ : C := e₀.1.1
      have hd₀c : G.edge d₀ c := e₀.2
      have hne : d₀ ≠ c := fun h ↦ G.loopless c (h ▸ hd₀c)
      let eIn : G.InputSet c := ⟨e₀, rfl⟩
      have hshift := congrFun (hlap.apply_add_const (Pi.single d₀ s) t) c
      have hexp : ∀ r : ℝ,
          f (Pi.single d₀ s + fun _ ↦ r) c - f (fun _ ↦ r) c =
            Φ (Quotient.mk G.edgeRel e₀) (r, r + s) -
              Φ (Quotient.mk G.edgeRel e₀) (r, r) := fun r ↦ by
        let y : C → ℝ := Pi.single d₀ s + fun _ ↦ r
        rw [hf_eq y c, hf_eq (fun _ ↦ r) c]
        have hsum_sub :
            (c₀ c + ∑ e : G.InputSet c, Φ (Quotient.mk G.edgeRel e.1) (y c, y e.1.1.1)) -
              (c₀ c + ∑ e : G.InputSet c, Φ (Quotient.mk G.edgeRel e.1) (r, r)) =
              ∑ e : G.InputSet c,
                (Φ (Quotient.mk G.edgeRel e.1) (y c, y e.1.1.1) -
                  Φ (Quotient.mk G.edgeRel e.1) (r, r)) := by
          rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
        rw [hsum_sub, Finset.sum_eq_single eIn]
        · simp [y, eIn, c, d₀, Pi.single_eq_of_ne hne.symm, add_comm]
        · intro e _ he
          have hne_e : e.1.1.1 ≠ d₀ := fun ht ↦ he ((inputSet_eq_iff_tail_eq e eIn).mpr ht)
          simp [y, Pi.single_eq_of_ne hne.symm, Pi.single_eq_of_ne hne_e]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ eIn))
      have h_t := hexp t
      have h_0 := hexp 0
      have hzero_eq : (Pi.single d₀ s + fun _ : C ↦ (0 : ℝ)) = Pi.single d₀ s := by ext a; simp
      have hzero_fn : (fun _ : C ↦ (0 : ℝ)) = 0 := rfl
      rw [hzero_eq, hzero_fn, zero_add] at h_0
      have hf_t : f (fun _ ↦ t) c = f 0 c := by
        simpa using congrFun (hlap.apply_add_const 0 t) c
      rw [hshift, hf_t] at h_t
      exact h_t.symm.trans h_0
    let φ : Quotient G.edgeRel → ℝ → ℝ := fun ξ w ↦ Φ ξ (0, w) - Φ ξ (0, 0)
    have hφ_cd : ∀ ξ, ContDiff ℝ 1 (φ ξ) := fun ξ ↦
      ((hΦ ξ).comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const
    have hφ_diff : ∀ ξ, Differentiable ℝ (φ ξ) := fun ξ ↦ (hφ_cd ξ).differentiable one_ne_zero
    have hf_rep : ∀ (x : C → ℝ) (c : C),
        f x c = f 0 c + ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) := by
      intro x c
      rw [hf_eq x c, ← hconst_shift (x c) c, add_assoc]
      congr 1
      have hsum_eq :
          (∑ e : G.InputSet c, Φ (Quotient.mk G.edgeRel e.1) (x c, x e.1.1.1)) =
            (∑ e : G.InputSet c, Φ (Quotient.mk G.edgeRel e.1) (x c, x c)) +
              ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hs := hedge_shift e.1 (x c) (x e.1.1.1 - x c)
        simp only [add_sub_cancel] at hs
        dsimp only [φ]; linarith
      convert hsum_eq
    let k : Quotient G.inputEquivRel → ℝ :=
      Quotient.lift (fun c : C ↦ f 0 c) fun c d ⟨β⟩ ↦
        hf_adm.pullback β rfl (fun _ ↦ rfl)
    refine ⟨k, φ, hφ_cd, fun ξ u ↦ ?_, fun x c ↦ ?_⟩
    · rcases Quotient.exists_rep ξ with ⟨⟨⟨b, a⟩, hba⟩, rfl⟩
      let ξ₀ := Quotient.mk G.edgeRel ⟨(b, a), hba⟩
      have hab : G.edge a b := hbi.edge_symm hba
      have hne : b ≠ a := fun h ↦ G.loopless a (h ▸ hba)
      have hξ_eq : Quotient.mk G.edgeRel ⟨(a, b), hab⟩ = ξ₀ :=
        Quotient.sound (hbi.edgeRel_swap hab hba)
      have hderiv_even : ∀ w : ℝ, deriv (φ ξ₀) w = deriv (φ ξ₀) (-w) := fun w ↦ by
        let x : C → ℝ := Pi.single b w
        have hJ1 := jacobianMatrix_diff_sum_offDiag hφ_diff hf_rep x hne
        have hJ2 := jacobianMatrix_diff_sum_offDiag hφ_diff hf_rep x hne.symm
        simp only [hba, hab, ↓reduceDIte, hξ_eq, x, Pi.single_eq_same,
          Pi.single_eq_of_ne hne.symm, sub_zero, zero_sub] at hJ1 hJ2
        exact hJ1.symm.trans (((hlap.isSymm_jacobianMatrix x).apply b a).trans hJ2)
      let ψ_odd : ℝ → ℝ := fun w ↦ φ ξ₀ w + φ ξ₀ (-w)
      have hψ_deriv : ∀ w : ℝ, HasDerivAt ψ_odd 0 w := fun w ↦ by
        have hd1 := (hφ_diff ξ₀ w).hasDerivAt
        have hd2 := (hφ_diff ξ₀ (-w)).hasDerivAt.comp w (hasDerivAt_id w).neg
        refine (hd1.add hd2).congr_deriv ?_
        rw [← hderiv_even w]; ring
      have hψ_const : ψ_odd u = ψ_odd 0 :=
        is_const_of_deriv_eq_zero (fun w ↦ (hψ_deriv w).differentiableAt)
          (fun w ↦ (hψ_deriv w).deriv) u 0
      have hφ0 : φ ξ₀ 0 = 0 := by simp [φ]
      dsimp only [ψ_odd] at hψ_const
      rw [neg_zero, hφ0, add_zero] at hψ_const
      linarith
    · dsimp only [k]
      rw [hf_rep x c]
      congr 1
  · rintro ⟨k, φ, hφ_cd, hodd, hf_eq⟩
    have hφ_diff : ∀ ξ, Differentiable ℝ (φ ξ) := fun ξ ↦ (hφ_cd ξ).differentiable one_ne_zero
    have hf_eq' : ∀ (x : C → ℝ) (c : C),
        f x c = k (Quotient.mk G.inputEquivRel c) +
          ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) := fun x c ↦ by
      rw [hf_eq x c]
    have hadd : G.HasAdditiveStructure f := by
      refine ⟨fun c ↦ k (Quotient.mk G.inputEquivRel c), fun ξ p ↦ φ ξ (p.2 - p.1),
        fun ξ ↦ (hφ_cd ξ).comp (contDiff_snd.sub contDiff_fst), fun x c ↦ hf_eq' x c⟩
    have hcd_f : ContDiff ℝ 1 f := by
      rw [contDiff_pi]
      intro c
      have hfn : (fun x : C → ℝ ↦ f x c) = fun x ↦
          k (Quotient.mk G.inputEquivRel c) +
            ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) :=
        funext fun x ↦ hf_eq' x c
      rw [hfn]
      refine contDiff_const.add (ContDiff.sum fun e _ ↦ (hφ_cd _).comp ?_)
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.1.1.1).contDiff.sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) c).contDiff
    refine ⟨⟨hcd_f, fun x ↦ Matrix.isLaplacian_iff_sum_eq_zero.mpr ⟨?_, ?_⟩⟩, hadd⟩
    · refine Matrix.IsSymm.ext fun c d ↦ ?_
      by_cases hcd : c = d
      · subst hcd; rfl
      · have hdc : d ≠ c := Ne.symm hcd
        rw [jacobianMatrix_diff_sum_offDiag hφ_diff hf_eq' x hdc,
          jacobianMatrix_diff_sum_offDiag hφ_diff hf_eq' x hcd]
        by_cases hedge : G.edge d c
        · have hedge' : G.edge c d := hbi.edge_symm hedge
          have hξ : Quotient.mk G.edgeRel ⟨(c, d), hedge'⟩ =
              Quotient.mk G.edgeRel ⟨(d, c), hedge⟩ :=
            Quotient.sound (hbi.edgeRel_swap hedge' hedge)
          simp only [hedge, hedge', ↓reduceDIte, hξ]
          have hev := deriv_even_of_odd (hφ_diff (Quotient.mk G.edgeRel ⟨(d, c), hedge⟩))
            (hodd (Quotient.mk G.edgeRel ⟨(d, c), hedge⟩)) (x d - x c)
          simpa [neg_sub] using hev
        · have hedge' : ¬ G.edge c d := fun h ↦ hedge (hbi.edge_symm h)
          simp [hedge, hedge']
    · intro c
      have hfn : (fun y : C → ℝ ↦ f y c) = fun y ↦
          k (Quotient.mk G.inputEquivRel c) +
            ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (y e.1.1.1 - y c) :=
        funext fun y ↦ hf_eq' y c
      have hsum_single : (∑ d : C, Pi.single d (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
        ext a; simp [Finset.sum_apply, Pi.single_apply]
      have hdf :=
        (hasFDerivAt_diff_sum G (fun a ↦ k (Quotient.mk G.inputEquivRel a)) φ hφ_diff x c).fderiv
      calc ∑ d : C, jacobianMatrix f x c d
        _ = fderiv ℝ (fun y ↦ f y c) x (∑ d : C, Pi.single d 1) := by
            simp [jacobianMatrix_apply, map_sum]
        _ = fderiv ℝ (fun y ↦ f y c) x (fun _ ↦ 1) := by rw [hsum_single]
        _ = 0 := by rw [hfn, hdf]; simp

/-! #### Sharpness of the Edge-Type Coupling Rule on the 3-Cell Path Network -/

/-- The 3-cell undirected path network `0 — 1 — 2` with identical cells and a single edge class. -/
def path3Network : CoupledCellNetwork (Fin 3) :=
  CoupledCellNetwork.ofSimpleGraph
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
      loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }

/-- Quadratic pairwise-coupled Laplacian map on `Fin 3 → ℝ` violating the edge-type coupling rule
`(a, b) ~_E (c, d) → φ_{ba} = φ_{dc}`. -/
def path3QuadraticMap (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(x 1 - x 0) ^ 2, -(x 1 - x 0) ^ 2 - (x 1 - x 2) ^ 2, (x 1 - x 2) ^ 2]

theorem path3QuadraticMap_def (x : Fin 3 → ℝ) :
    path3QuadraticMap x =
      ![(x 1 - x 0) ^ 2, -(x 1 - x 0) ^ 2 - (x 1 - x 2) ^ 2, (x 1 - x 2) ^ 2] := rfl

private lemma path3Network_input_unique_zero (e : path3Network.InputSet 0) : e.1.1.1 = 1 := by
  rcases e with ⟨⟨⟨i, j⟩, hij⟩, hhead⟩
  change j = 0 at hhead
  change (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) at hij
  subst hhead
  rcases hij with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact False.elim (by cases h)
  · rfl
  · exact False.elim (by cases h)
  · exact False.elim (by cases h)

private lemma path3Network_input_unique_two (e : path3Network.InputSet 2) : e.1.1.1 = 1 := by
  rcases e with ⟨⟨⟨i, j⟩, hij⟩, hhead⟩
  change j = 2 at hhead
  change (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) at hij
  subst hhead
  rcases hij with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
  · exact False.elim (by cases h)
  · exact False.elim (by cases h)
  · rfl
  · exact False.elim (by cases h)

private noncomputable instance instFintypePath3InputSet (c : Fin 3) :
    Fintype (path3Network.InputSet c) :=
  Fintype.ofFinite _

private lemma path3Network_card_inputSet_zero : Fintype.card (path3Network.InputSet 0) = 1 := by
  have heq : path3Network.InputSet 0 ≃ ({1} : Finset (Fin 3)) :=
    (path3Network.inputSetEquiv 0).trans
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v, by
          change (v = 0 ∧ (0 : Fin 3) = 1) ∨ (v = 1 ∧ (0 : Fin 3) = 0) ∨
            (v = 1 ∧ (0 : Fin 3) = 2) ∨ (v = 2 ∧ (0 : Fin 3) = 1) at hv
          fin_cases v <;> simp_all⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v, by
          rw [Finset.mem_singleton] at hv; subst hv; simp [path3Network]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq]; simp

private lemma path3Network_card_inputSet_two : Fintype.card (path3Network.InputSet 2) = 1 := by
  have heq : path3Network.InputSet 2 ≃ ({1} : Finset (Fin 3)) :=
    (path3Network.inputSetEquiv 2).trans
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v, by
          change (v = 0 ∧ (2 : Fin 3) = 1) ∨ (v = 1 ∧ (2 : Fin 3) = 0) ∨
            (v = 1 ∧ (2 : Fin 3) = 2) ∨ (v = 2 ∧ (2 : Fin 3) = 1) at hv
          fin_cases v <;> simp_all⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v, by
          rw [Finset.mem_singleton] at hv; subst hv; simp [path3Network]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq]; simp

private lemma path3Network_card_inputSet_one : Fintype.card (path3Network.InputSet 1) = 2 := by
  have heq : path3Network.InputSet 1 ≃ ({0, 2} : Finset (Fin 3)) :=
    (path3Network.inputSetEquiv 1).trans
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v, by
          change (v = 0 ∧ (1 : Fin 3) = 1) ∨ (v = 1 ∧ (1 : Fin 3) = 0) ∨
            (v = 1 ∧ (1 : Fin 3) = 2) ∨ (v = 2 ∧ (1 : Fin 3) = 1) at hv
          fin_cases v <;> simp_all⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v, by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> simp [path3Network]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq]; decide

private lemma path3Network_input_one_cases (e : path3Network.InputSet 1) :
    e.1.1.1 = 0 ∨ e.1.1.1 = 2 := by
  rcases e with ⟨⟨⟨i, j⟩, hij⟩, hj⟩
  change j = 1 at hj
  change (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) at hij
  subst hj
  rcases hij with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
  · left; rfl
  · exact False.elim (by cases h)
  · exact False.elim (by cases h)
  · right; rfl

/-- Sharpness witness for the edge-type coupling rule: on the bidirected 3-cell path network
`path3Network`, `path3QuadraticMap` is `path3Network`-admissible, is a Laplacian map, and admits a
$C^1$ pairwise decomposition `∑_{d ≠ c} φ_{cd}(x_c, x_d)`, yet cannot be written as an odd
edge-class coupling sum (and hence does not satisfy `path3Network.HasAdditiveStructure`). -/
theorem not_odd_without_couplingRule_witness :
    path3Network.IsBidirected ∧
      path3Network.IsAdmissible path3QuadraticMap ∧
      IsLaplacianMap path3QuadraticMap ∧
      (∃ φ : Fin 3 → Fin 3 → ℝ × ℝ → ℝ,
        (∀ c d, ContDiff ℝ 1 (φ c d)) ∧
        ∀ (x : Fin 3 → ℝ) (c : Fin 3),
          path3QuadraticMap x c = ∑ d ∈ Finset.univ.filter (· ≠ c), φ c d (x c, x d)) ∧
      (¬ ∃ (k : Quotient path3Network.inputEquivRel → ℝ)
          (φ : Quotient path3Network.edgeRel → ℝ → ℝ),
          (∀ ξ u, φ ξ (-u) = -φ ξ u) ∧
          ∀ (x : Fin 3 → ℝ) (c : Fin 3),
            let _ : Fintype (path3Network.InputSet c) := Fintype.ofFinite _
            path3QuadraticMap x c = k (Quotient.mk path3Network.inputEquivRel c) +
              ∑ e : path3Network.InputSet c,
                φ (Quotient.mk path3Network.edgeRel e.1) (x e.1.1.1 - x c)) ∧
      ¬ path3Network.HasAdditiveStructure path3QuadraticMap := by
  classical
  have hbi : path3Network.IsBidirected := CoupledCellNetwork.isBidirected_ofSimpleGraph _
  let e10 : path3Network.InputSet 0 :=
    ⟨⟨(1, 0), by change (1 : Fin 3) = 0 ∧ (0 : Fin 3) = 1 ∨ (1 = 1 ∧ 0 = 0) ∨ _; simp⟩, rfl⟩
  let e01 : path3Network.InputSet 1 :=
    ⟨⟨(0, 1), by change (0 : Fin 3) = 0 ∧ (1 : Fin 3) = 1 ∨ _; simp⟩, rfl⟩
  let e21 : path3Network.InputSet 1 :=
    ⟨⟨(2, 1), by change _ ∨ _ ∨ _ ∨ ((2 : Fin 3) = 2 ∧ (1 : Fin 3) = 1); simp⟩, rfl⟩
  let e12 : path3Network.InputSet 2 :=
    ⟨⟨(1, 2), by change _ ∨ _ ∨ ((1 : Fin 3) = 1 ∧ (2 : Fin 3) = 2) ∨ _; simp⟩, rfl⟩
  have hadm : path3Network.IsAdmissible path3QuadraticMap := by
    refine ⟨fun c x y hc hin ↦ ?_, fun c d β x y hcd hin ↦ ?_⟩
    · fin_cases c
      · have h1 := hin e10; change x 1 = y 1 at h1; change x 0 = y 0 at hc
        change (x 1 - x 0) ^ 2 = (y 1 - y 0) ^ 2; rw [h1, hc]
      · have h0 := hin e01; have h2 := hin e21
        change x 0 = y 0 at h0; change x 2 = y 2 at h2; change x 1 = y 1 at hc
        change -(x 1 - x 0) ^ 2 - (x 1 - x 2) ^ 2 = -(y 1 - y 0) ^ 2 - (y 1 - y 2) ^ 2
        rw [hc, h0, h2]
      · have h1 := hin e12; change x 1 = y 1 at h1; change x 2 = y 2 at hc
        change (x 1 - x 2) ^ 2 = (y 1 - y 2) ^ 2; rw [h1, hc]
    · suffices ∀ (a b : Fin 3) (β' : path3Network.InputEquiv a b),
          x a = y b → (∀ e : path3Network.InputSet a, x e.1.1.1 = y (β' e).1.1.1) →
            path3QuadraticMap x a = path3QuadraticMap y b from this c d β hcd hin
      intro a b β' hab hin'
      have hcard := Fintype.card_congr β'.toEquiv
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl
      · have h1 := hin' e10
        rw [path3Network_input_unique_zero (β' e10)] at h1
        change x 1 = y 1 at h1; change (x 1 - x 0) ^ 2 = (y 1 - y 0) ^ 2
        have hab0 : x 0 = y 0 := hab
        rw [hab0, h1]
      · exact False.elim (by
          have h0' : Fintype.card (path3Network.InputSet ⟨0, ha⟩) = 1 :=
            path3Network_card_inputSet_zero
          have h1' : Fintype.card (path3Network.InputSet ⟨1, hb⟩) = 2 :=
            path3Network_card_inputSet_one
          have h12 : (1 : ℕ) = 2 := h0'.symm.trans (hcard.trans h1')
          omega)
      · have h1 := hin' e10
        rw [path3Network_input_unique_two (β' e10)] at h1
        change x 1 = y 1 at h1; change (x 1 - x 0) ^ 2 = (y 1 - y 2) ^ 2
        have hab02 : x 0 = y 2 := hab
        rw [hab02, h1]
      · exact False.elim (by
          have h0' : Fintype.card (path3Network.InputSet ⟨0, hb⟩) = 1 :=
            path3Network_card_inputSet_zero
          have h1' : Fintype.card (path3Network.InputSet ⟨1, ha⟩) = 2 :=
            path3Network_card_inputSet_one
          have h21 : (2 : ℕ) = 1 := h1'.symm.trans (hcard.trans h0')
          omega)
      · have h0_mem := path3Network_input_one_cases (β' e01)
        have h2_mem := path3Network_input_one_cases (β' e21)
        have hne_β : (β' e01).1.1.1 ≠ (β' e21).1.1.1 := fun ht ↦ by
          have heq : β' e01 = β' e21 := (inputSet_eq_iff_tail_eq _ _).mpr ht
          have he02 : e01 = e21 := β'.toEquiv.injective heq
          have : (0 : Fin 3) = 2 := congrArg (fun z : path3Network.InputSet 1 ↦ z.1.1.1) he02
          norm_num at this
        have hin0 := hin' e01; have hin2 := hin' e21
        change x 0 = y (β' e01).1.1.1 at hin0
        change x 2 = y (β' e21).1.1.1 at hin2
        have hab11 : x 1 = y 1 := hab
        rcases h0_mem with h0 | h0 <;> rcases h2_mem with h2 | h2
        · exact False.elim (hne_β (h0.trans h2.symm))
        · rw [h0] at hin0; rw [h2] at hin2
          change -(x 1 - x 0) ^ 2 - (x 1 - x 2) ^ 2 = -(y 1 - y 0) ^ 2 - (y 1 - y 2) ^ 2
          rw [hab11, hin0, hin2]
        · rw [h0] at hin0; rw [h2] at hin2
          change -(x 1 - x 0) ^ 2 - (x 1 - x 2) ^ 2 = -(y 1 - y 0) ^ 2 - (y 1 - y 2) ^ 2
          rw [hab11, hin0, hin2]; ring
        · exact False.elim (hne_β (h0.trans h2.symm))
      · exact False.elim (by
          have h1' : Fintype.card (path3Network.InputSet ⟨1, ha⟩) = 2 :=
            path3Network_card_inputSet_one
          have h2' : Fintype.card (path3Network.InputSet ⟨2, hb⟩) = 1 :=
            path3Network_card_inputSet_two
          have h21 : (2 : ℕ) = 1 := h1'.symm.trans (hcard.trans h2')
          omega)
      · have h1 := hin' e12
        rw [path3Network_input_unique_zero (β' e12)] at h1
        change x 1 = y 1 at h1
        change (x 1 - x 2) ^ 2 = (y 1 - y 0) ^ 2
        have hab20 : x 2 = y 0 := hab
        rw [hab20, h1]
      · exact False.elim (by
          have h2' : Fintype.card (path3Network.InputSet ⟨2, ha⟩) = 1 :=
            path3Network_card_inputSet_two
          have h1' : Fintype.card (path3Network.InputSet ⟨1, hb⟩) = 2 :=
            path3Network_card_inputSet_one
          have h12 : (1 : ℕ) = 2 := h2'.symm.trans (hcard.trans h1')
          omega)
      · have h1 := hin' e12
        rw [path3Network_input_unique_two (β' e12)] at h1
        change x 1 = y 1 at h1
        change (x 1 - x 2) ^ 2 = (y 1 - y 2) ^ 2
        have hab22 : x 2 = y 2 := hab
        rw [hab22, h1]
  have hlap : IsLaplacianMap path3QuadraticMap := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
    let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
    have hcd : ContDiff ℝ 1 path3QuadraticMap := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact (p1.contDiff.sub p0.contDiff).pow 2
      · exact ((p1.contDiff.sub p0.contDiff).pow 2).neg.sub ((p1.contDiff.sub p2.contDiff).pow 2)
      · exact (p1.contDiff.sub p2.contDiff).pow 2
    refine ⟨hcd, fun x ↦ ?_⟩
    have hd0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ path3QuadraticMap y 0)
        ((2 * (x 1 - x 0)) • (p1 - p0)) x := by
      have hsub : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 - y 0) (p1 - p0) x :=
        p1.hasFDerivAt.fun_sub p0.hasFDerivAt
      have hmul : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 1 - y 0) * (y 1 - y 0))
          ((2 * (x 1 - x 0)) • (p1 - p0)) x := by
        have hm := hsub.fun_mul hsub
        rwa [show ((x 1 - x 0) • (p1 - p0) + (x 1 - x 0) • (p1 - p0)) =
            (2 * (x 1 - x 0)) • (p1 - p0) by
          ext v; simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]; ring] at hm
      exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [path3QuadraticMap, sq])
    have hd2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ path3QuadraticMap y 2)
        ((2 * (x 1 - x 2)) • (p1 - p2)) x := by
      have hsub : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 - y 2) (p1 - p2) x :=
        p1.hasFDerivAt.fun_sub p2.hasFDerivAt
      have hmul : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 1 - y 2) * (y 1 - y 2))
          ((2 * (x 1 - x 2)) • (p1 - p2)) x := by
        have hm := hsub.fun_mul hsub
        rwa [show ((x 1 - x 2) • (p1 - p2) + (x 1 - x 2) • (p1 - p2)) =
            (2 * (x 1 - x 2)) • (p1 - p2) by
          ext v; simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]; ring] at hm
      exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [path3QuadraticMap, sq])
    have hd1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ path3QuadraticMap y 1)
        (-((2 * (x 1 - x 0)) • (p1 - p0)) - ((2 * (x 1 - x 2)) • (p1 - p2))) x := by
      have hfn : (fun y : Fin 3 → ℝ ↦ path3QuadraticMap y 1) =
          fun y ↦ -path3QuadraticMap y 0 - path3QuadraticMap y 2 := by
        ext y; simp [path3QuadraticMap]
      rw [hfn]; exact hd0.neg.sub hd2
    refine Matrix.isLaplacian_iff_sum_eq_zero.mpr ⟨Matrix.IsSymm.ext fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp [jacobianMatrix_apply, hd0.fderiv, hd1.fderiv, hd2.fderiv, p0, p1, p2]
    · fin_cases i <;>
        simp [Fin.sum_univ_three, jacobianMatrix_apply, hd0.fderiv, hd1.fderiv, hd2.fderiv,
          p0, p1, p2]
  have hpair : ∃ φ : Fin 3 → Fin 3 → ℝ × ℝ → ℝ,
      (∀ c d, ContDiff ℝ 1 (φ c d)) ∧
      ∀ (x : Fin 3 → ℝ) (c : Fin 3),
        path3QuadraticMap x c = ∑ d ∈ Finset.univ.filter (· ≠ c), φ c d (x c, x d) := by
    let φ : Fin 3 → Fin 3 → ℝ × ℝ → ℝ := fun c d p ↦
      if c = 0 ∧ d = 1 then (p.2 - p.1) ^ 2
      else if c = 1 ∧ (d = 0 ∨ d = 2) then -(p.1 - p.2) ^ 2
      else if c = 2 ∧ d = 1 then (p.2 - p.1) ^ 2
      else 0
    refine ⟨φ, fun c d ↦ ?_, fun x c ↦ ?_⟩
    · have hp1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ 2) :=
        (contDiff_snd.sub contDiff_fst).pow 2
      have hp2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ -(p.1 - p.2) ^ 2) :=
        ((contDiff_fst.sub contDiff_snd).pow 2).neg
      fin_cases c <;> fin_cases d <;> simp only [φ] <;>
        first | exact hp1 | exact hp2 | exact contDiff_const
    · fin_cases c <;>
        simp [path3QuadraticMap, φ, Finset.sum_filter, Fin.sum_univ_three]; ring
  have hnot_odd : ¬ ∃ (k : Quotient path3Network.inputEquivRel → ℝ)
      (φ : Quotient path3Network.edgeRel → ℝ → ℝ),
      (∀ ξ u, φ ξ (-u) = -φ ξ u) ∧
      ∀ (x : Fin 3 → ℝ) (c : Fin 3),
        path3QuadraticMap x c = k (Quotient.mk path3Network.inputEquivRel c) +
          ∑ e : path3Network.InputSet c,
            φ (Quotient.mk path3Network.edgeRel e.1) (x e.1.1.1 - x c) := by
    rintro ⟨k, φ, hodd, hf_eq⟩
    have hsum_single : ∀ x : Fin 3 → ℝ,
        (∑ e : path3Network.InputSet 0,
            φ (Quotient.mk path3Network.edgeRel e.1) (x e.1.1.1 - x 0)) =
          φ (Quotient.mk path3Network.edgeRel e10.1) (x 1 - x 0) := fun x ↦ by
      refine Finset.sum_eq_single e10 (fun e _ he ↦ ?_) (fun hmem ↦ ?_)
      · exact False.elim
          (he ((inputSet_eq_iff_tail_eq e e10).mpr (path3Network_input_unique_zero e)))
      · exact False.elim (hmem (Finset.mem_univ e10))
    let ξ₀ := Quotient.mk path3Network.edgeRel e10.1
    have h0 := hf_eq (0 : Fin 3 → ℝ) 0
    have hpos := hf_eq ![0, 1, 0] 0
    have hneg := hf_eq ![0, -1, 0] 0
    rw [hsum_single] at h0 hpos hneg
    have hφ0 : φ ξ₀ 0 = 0 := by
      have h0' := hodd ξ₀ 0
      rw [neg_zero] at h0'
      linarith
    simp only [path3QuadraticMap, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      sub_zero] at h0 hpos hneg
    rw [hφ0, add_zero] at h0
    have hod1 := hodd ξ₀ 1
    linarith
  have hnot_add : ¬ path3Network.HasAdditiveStructure path3QuadraticMap := fun hadd ↦ by
    obtain ⟨k, φ, _, hodd, hf_eq⟩ :=
      (isLaplacianMap_and_hasAdditiveStructure_iff hbi hadm).mp ⟨hlap, hadd⟩
    exact hnot_odd ⟨k, φ, hodd, fun x c ↦ by
      rw [hf_eq x c]⟩
  refine ⟨hbi, hadm, hlap, hpair, ?_, hnot_add⟩
  intro hex; apply hnot_odd
  rcases hex with ⟨k, φ, hodd, hf_eq⟩
  exact ⟨k, φ, hodd, fun x c ↦ by
    rw [hf_eq x c]⟩

/-! #### Negative-Gradient Characterization of Additive Laplacian Maps (Corollary 4.12) -/

private def sigmaInputEquivEdge {C : Type*} (G : CoupledCellNetwork C) :
    (Σ c : C, G.InputSet c) ≃ G.Edge where
  toFun s := s.2.1
  invFun e := ⟨e.1.2, ⟨e, rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl
  right_inv _ := rfl

private def edgeRevEquiv {C : Type*} {G : CoupledCellNetwork C} (hbi : G.IsBidirected) :
    G.Edge ≃ G.Edge where
  toFun e := ⟨(e.1.2, e.1.1), hbi.edge_symm e.2⟩
  invFun e := ⟨(e.1.2, e.1.1), hbi.edge_symm e.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma fderiv_even_edge_potential_single {C : Type*} [Fintype C] [DecidableEq C]
    {G : CoupledCellNetwork C} [Fintype G.Edge] [∀ c, Fintype (G.InputSet c)]
    (hbi : G.IsBidirected)
    {ψ : Quotient G.edgeRel → ℝ → ℝ} (hψ : ∀ ξ, Differentiable ℝ (ψ ξ))
    (heven : ∀ ξ u, ψ ξ (-u) = ψ ξ u) (k : Quotient G.inputEquivRel → ℝ)
    (x : C → ℝ) (c : C) :
    fderiv ℝ
      (fun y : C → ℝ ↦
        (∑ e : G.Edge, ψ (Quotient.mk G.edgeRel e) (y e.head - y e.tail)) +
          ∑ a : C, k (Quotient.mk G.inputEquivRel a) * y a) x (Pi.single c 1) =
      k (Quotient.mk G.inputEquivRel c) -
        ∑ e : G.InputSet c,
          2 * deriv (ψ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c) := by
  have hed : HasFDerivAt
      (fun y : C → ℝ ↦ ∑ e : G.Edge, ψ (Quotient.mk G.edgeRel e) (y e.head - y e.tail))
      (∑ e : G.Edge,
        deriv (ψ (Quotient.mk G.edgeRel e)) (x e.head - x e.tail) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.head -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.tail)) x := by
    have hterm : ∀ e : G.Edge,
        HasFDerivAt (fun y : C → ℝ ↦ ψ (Quotient.mk G.edgeRel e) (y e.head - y e.tail))
          (deriv (ψ (Quotient.mk G.edgeRel e)) (x e.head - x e.tail) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.head -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) e.tail)) x := fun e ↦ by
      let pHead : (C → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e.head
      let pTail : (C → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e.tail
      have hlin : HasFDerivAt (fun y : C → ℝ ↦ y e.head - y e.tail) (pHead - pTail) x :=
        pHead.hasFDerivAt.fun_sub pTail.hasFDerivAt
      exact ((hψ (Quotient.mk G.edgeRel e) (x e.head - x e.tail)).hasDerivAt.comp_hasFDerivAt
        x hlin)
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun e _ ↦ hterm e
  have hlin : HasFDerivAt
      (fun y : C → ℝ ↦ ∑ a : C, k (Quotient.mk G.inputEquivRel a) * y a)
      (∑ a : C, k (Quotient.mk G.inputEquivRel a) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) a) x := by
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) a).hasFDerivAt (x := x)).const_mul
        (k (Quotient.mk G.inputEquivRel a))
  rw [(hed.fun_add hlin).fderiv]
  simp only [add_apply, sum_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  have hk_sum : (∑ a : C, k (Quotient.mk G.inputEquivRel a) * (Pi.single c (1 : ℝ) : C → ℝ) a) =
      k (Quotient.mk G.inputEquivRel c) := by
    rw [Finset.sum_eq_single c (fun a _ ha ↦ by
        rw [Pi.single_eq_of_ne ha, mul_zero])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ c)))]
    rw [Pi.single_eq_same, mul_one]
  rw [hk_sum]
  have hsplit :
      (∑ e : G.Edge,
          deriv (ψ (Quotient.mk G.edgeRel e)) (x e.head - x e.tail) *
            ((Pi.single c (1 : ℝ) : C → ℝ) e.head - (Pi.single c (1 : ℝ) : C → ℝ) e.tail)) =
        (∑ e : G.Edge,
            deriv (ψ (Quotient.mk G.edgeRel e)) (x e.head - x e.tail) *
              (Pi.single c (1 : ℝ) : C → ℝ) e.head) -
          (∑ e : G.Edge,
            deriv (ψ (Quotient.mk G.edgeRel e)) (x e.head - x e.tail) *
              (Pi.single c (1 : ℝ) : C → ℝ) e.tail) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hhead_sum :
      (∑ e : G.Edge,
          deriv (ψ (Quotient.mk G.edgeRel e)) (x e.head - x e.tail) *
            (Pi.single c (1 : ℝ) : C → ℝ) e.head) =
        -∑ e : G.InputSet c, deriv (ψ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c) := by
    have hsigma :
        (∑ e : G.Edge,
            deriv (ψ (Quotient.mk G.edgeRel e)) (x e.head - x e.tail) *
              (Pi.single c (1 : ℝ) : C → ℝ) e.head) =
          ∑ s : Σ a : C, G.InputSet a,
            deriv (ψ (Quotient.mk G.edgeRel s.2.1)) (x s.2.1.head - x s.2.1.tail) *
              (Pi.single c (1 : ℝ) : C → ℝ) s.2.1.head :=
      (Fintype.sum_equiv (sigmaInputEquivEdge G)
        (fun s : Σ a : C, G.InputSet a ↦
          deriv (ψ (Quotient.mk G.edgeRel s.2.1)) (x s.2.1.head - x s.2.1.tail) *
            (Pi.single c (1 : ℝ) : C → ℝ) s.2.1.head)
        (fun e : G.Edge ↦
          deriv (ψ (Quotient.mk G.edgeRel e)) (x e.head - x e.tail) *
            (Pi.single c (1 : ℝ) : C → ℝ) e.head)
        (fun _ ↦ rfl)).symm
    rw [hsigma, Fintype.sum_sigma, Finset.sum_eq_single c]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hehead : e.1.head = c := e.2
      have hetail : e.1.tail = e.1.1.1 := rfl
      rw [hehead, hetail, Pi.single_eq_same, mul_one]
      have hodd := deriv_odd_of_even (hψ (Quotient.mk G.edgeRel e.1))
        (heven (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c)
      simpa [neg_sub] using hodd
    · intro a _ ha
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hehead : e.1.head = a := e.2
      rw [hehead, Pi.single_eq_of_ne ha, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ c))
  have htail_sum :
      (∑ e : G.Edge,
          deriv (ψ (Quotient.mk G.edgeRel e)) (x e.head - x e.tail) *
            (Pi.single c (1 : ℝ) : C → ℝ) e.tail) =
        ∑ e : G.InputSet c, deriv (ψ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c) := by
    have hrev : (∑ e : G.Edge,
        deriv (ψ (Quotient.mk G.edgeRel e)) (x e.head - x e.tail) *
          (Pi.single c (1 : ℝ) : C → ℝ) e.tail) =
        ∑ e : G.Edge,
          deriv (ψ (Quotient.mk G.edgeRel e)) (x e.tail - x e.head) *
            (Pi.single c (1 : ℝ) : C → ℝ) e.head := by
      refine Fintype.sum_equiv (edgeRevEquiv hbi) _ _ fun e ↦ ?_
      have hq : Quotient.mk G.edgeRel (edgeRevEquiv hbi e) = Quotient.mk G.edgeRel e :=
        Quotient.sound (hbi.edgeRel_swap (hbi.edge_symm e.2) e.2)
      rw [hq]; rfl
    have hsigma :
        (∑ e : G.Edge,
            deriv (ψ (Quotient.mk G.edgeRel e)) (x e.tail - x e.head) *
              (Pi.single c (1 : ℝ) : C → ℝ) e.head) =
          ∑ s : Σ a : C, G.InputSet a,
            deriv (ψ (Quotient.mk G.edgeRel s.2.1)) (x s.2.1.tail - x s.2.1.head) *
              (Pi.single c (1 : ℝ) : C → ℝ) s.2.1.head :=
      (Fintype.sum_equiv (sigmaInputEquivEdge G)
        (fun s : Σ a : C, G.InputSet a ↦
          deriv (ψ (Quotient.mk G.edgeRel s.2.1)) (x s.2.1.tail - x s.2.1.head) *
            (Pi.single c (1 : ℝ) : C → ℝ) s.2.1.head)
        (fun e : G.Edge ↦
          deriv (ψ (Quotient.mk G.edgeRel e)) (x e.tail - x e.head) *
            (Pi.single c (1 : ℝ) : C → ℝ) e.head)
        (fun _ ↦ rfl)).symm
    rw [hrev, hsigma, Fintype.sum_sigma, Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hehead : e.1.head = c := e.2
      have hetail : e.1.tail = e.1.1.1 := rfl
      rw [hehead, hetail, Pi.single_eq_same, mul_one]
    · intro a _ ha
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hehead : e.1.head = a := e.2
      rw [hehead, Pi.single_eq_of_ne ha, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ c))
  rw [hsplit, hhead_sum, htail_sum]
  have htwo :
      (-∑ e : G.InputSet c, deriv (ψ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c)) -
        (∑ e : G.InputSet c, deriv (ψ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c)) =
      -∑ e : G.InputSet c, 2 * deriv (ψ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c) := by
    rw [← Finset.mul_sum]; ring
  linarith

/-- Negative-gradient characterization of additive Laplacian maps on a bidirected coupled cell
network: `f` is a Laplacian map with `G`-additive structure if and only if `f = -∇g` for a
potential `g(x) = ∑_{e ∈ E} ψ_{[e]}(x_{head(e)} - x_{tail(e)}) + ∑_{c ∈ C} k_{[c]} x_c` with even
$C^2$ edge-class potentials `ψ` and input-class constants `k`. -/
theorem isLaplacianMap_and_hasAdditiveStructure_iff_neg_gradient
    {C : Type*} [Fintype C] [DecidableEq C] {G : CoupledCellNetwork C}
    (hbi : G.IsBidirected) {f : (C → ℝ) → (C → ℝ)} (hf_adm : G.IsAdmissible f) :
    IsLaplacianMap f ∧ G.HasAdditiveStructure f ↔
      ∃ (k : Quotient G.inputEquivRel → ℝ) (ψ : Quotient G.edgeRel → ℝ → ℝ),
        (∀ ξ, ContDiff ℝ 2 (ψ ξ)) ∧
        (∀ ξ u, ψ ξ (-u) = ψ ξ u) ∧
        let _ : Fintype G.Edge := Fintype.ofFinite _
        ∀ (x : C → ℝ) (c : C),
          f x c = -fderiv ℝ
            (fun y : C → ℝ ↦
              (∑ e : G.Edge, ψ (Quotient.mk G.edgeRel e) (y e.head - y e.tail)) +
                ∑ a : C, k (Quotient.mk G.inputEquivRel a) * y a) x (Pi.single c 1) := by
  classical
  let _ : Fintype G.Edge := Fintype.ofFinite _
  let _ : ∀ c, Fintype (G.InputSet c) := fun c ↦ Fintype.ofFinite _
  rw [isLaplacianMap_and_hasAdditiveStructure_iff hbi hf_adm]
  constructor
  · rintro ⟨k₀, φ, hφ_cd, hodd, hf_eq⟩
    let ψ : Quotient G.edgeRel → ℝ → ℝ := fun ξ u ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..u, φ ξ s
    have hψ_hasDeriv : ∀ ξ u, HasDerivAt (ψ ξ) ((1 / 2 : ℝ) * φ ξ u) u := fun ξ u ↦ by
      have hcont : Continuous (φ ξ) := (hφ_cd ξ).continuous
      exact (intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable 0 u) (hcont.stronglyMeasurableAtFilter _ _)
        hcont.continuousAt).const_mul (1 / 2 : ℝ)
    have hψ_diff : ∀ ξ, Differentiable ℝ (ψ ξ) := fun ξ u ↦ (hψ_hasDeriv ξ u).differentiableAt
    have hψ_deriv : ∀ ξ u, deriv (ψ ξ) u = (1 / 2 : ℝ) * φ ξ u := fun ξ u ↦ (hψ_hasDeriv ξ u).deriv
    have hψ_cd2 : ∀ ξ, ContDiff ℝ 2 (ψ ξ) := fun ξ ↦ by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨hψ_diff ξ, by simp, ?_⟩
      rw [show deriv (ψ ξ) = fun u ↦ (1 / 2 : ℝ) * φ ξ u from funext (hψ_deriv ξ)]
      exact contDiff_const.mul (hφ_cd ξ)
    have hψ_even : ∀ ξ u, ψ ξ (-u) = ψ ξ u := fun ξ u ↦ by
      let δ : ℝ → ℝ := fun w ↦ ψ ξ (-w) - ψ ξ w
      have hδ_deriv : ∀ w : ℝ, HasDerivAt δ 0 w := fun w ↦ by
        have hd1 := (hψ_hasDeriv ξ (-w)).comp w (hasDerivAt_id w).neg
        have hd2 := hψ_hasDeriv ξ w
        refine (hd1.sub hd2).congr_deriv ?_
        rw [hodd ξ w]; ring
      have hconst := is_const_of_deriv_eq_zero (fun w ↦ (hδ_deriv w).differentiableAt)
        (fun w ↦ (hδ_deriv w).deriv) u 0
      dsimp only [δ] at hconst
      rw [neg_zero, sub_self] at hconst
      linarith
    refine ⟨fun q ↦ -k₀ q, ψ, hψ_cd2, hψ_even, fun x c ↦ ?_⟩
    have hf_eq' : f x c = k₀ (Quotient.mk G.inputEquivRel c) +
        ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) := by
      convert hf_eq x c
    have hfd_eq := fderiv_even_edge_potential_single hbi hψ_diff hψ_even (fun q ↦ -k₀ q) x c
    have hsum_eq :
        (∑ e : G.InputSet c, 2 * deriv (ψ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c)) =
          ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) :=
      Finset.sum_congr rfl fun e _ ↦ by rw [hψ_deriv]; ring
    rw [hsum_eq] at hfd_eq
    have hgoal_fd :
        fderiv ℝ
          (fun y : C → ℝ ↦
            (∑ e : G.Edge, ψ (Quotient.mk G.edgeRel e) (y e.head - y e.tail)) +
              ∑ a : C, -k₀ (Quotient.mk G.inputEquivRel a) * y a) x (Pi.single c 1) =
          -k₀ (Quotient.mk G.inputEquivRel c) -
            ∑ e : G.InputSet c, φ (Quotient.mk G.edgeRel e.1) (x e.1.1.1 - x c) := by
      convert hfd_eq
    linarith
  · rintro ⟨k, ψ, hψ_cd2, heven, hf_grad⟩
    have hψ_diff : ∀ ξ, Differentiable ℝ (ψ ξ) := fun ξ ↦ (hψ_cd2 ξ).differentiable (by norm_num)
    have hψ_deriv_cd1 : ∀ ξ, ContDiff ℝ 1 (deriv (ψ ξ)) := fun ξ ↦ by
      have h := hψ_cd2 ξ
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv] at h
      exact h.2.2
    refine ⟨fun q ↦ -k q, fun ξ u ↦ 2 * deriv (ψ ξ) u,
      fun ξ ↦ contDiff_const.mul (hψ_deriv_cd1 ξ),
      fun ξ u ↦ by dsimp only; rw [deriv_odd_of_even (hψ_diff ξ) (heven ξ) u]; ring,
      fun x c ↦ ?_⟩
    have hf_grad' : f x c = -fderiv ℝ
        (fun y : C → ℝ ↦
          (∑ e : G.Edge, ψ (Quotient.mk G.edgeRel e) (y e.head - y e.tail)) +
            ∑ a : C, k (Quotient.mk G.inputEquivRel a) * y a) x (Pi.single c 1) := by
      convert hf_grad x c
    have hfd_eq := fderiv_even_edge_potential_single hbi hψ_diff heven k x c
    have hf_calc : f x c = -k (Quotient.mk G.inputEquivRel c) +
        ∑ e : G.InputSet c, 2 * deriv (ψ (Quotient.mk G.edgeRel e.1)) (x e.1.1.1 - x c) := by
      rw [hf_grad', hfd_eq]; ring
    convert hf_calc

/-! #### Six-Cell Nonhomogeneous Two-Edge-Color Network and Transposed-Edge Counterexample -/

/-- Exact printed six-cell map on `Fin 6 → ℝ` (`0`-indexed for cells `1..6`) with transposed
edge types in the fourth component `f_4` (index `3`). -/
def example413Printed (κ ℓ : ℝ) (θ φ : ℝ → ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![κ + θ (x 0 - x 1) + θ (x 0 - x 4) + φ (x 0 - x 5),
    κ + θ (x 1 - x 0) + θ (x 1 - x 3) + φ (x 1 - x 2),
    ℓ + φ (x 2 - x 1) + φ (x 2 - x 3),
    κ + θ (x 3 - x 1) + θ (x 3 - x 2) + φ (x 3 - x 4),
    κ + θ (x 4 - x 0) + θ (x 4 - x 3) + φ (x 4 - x 5),
    ℓ + φ (x 5 - x 0) + φ (x 5 - x 4)]

theorem example413Printed_def (κ ℓ : ℝ) (θ φ : ℝ → ℝ) (x : Fin 6 → ℝ) :
    example413Printed κ ℓ θ φ x =
      ![κ + θ (x 0 - x 1) + θ (x 0 - x 4) + φ (x 0 - x 5),
        κ + θ (x 1 - x 0) + θ (x 1 - x 3) + φ (x 1 - x 2),
        ℓ + φ (x 2 - x 1) + φ (x 2 - x 3),
        κ + θ (x 3 - x 1) + θ (x 3 - x 2) + φ (x 3 - x 4),
        κ + θ (x 4 - x 0) + θ (x 4 - x 3) + φ (x 4 - x 5),
        ℓ + φ (x 5 - x 0) + φ (x 5 - x 4)] := rfl

/-- Counterexample showing that `example413Printed` is not a Laplacian map for odd $C^1$ functions
`θ(t) = t` and `φ(t) = 2t`: its Jacobian at `0` has `(2, 3)` entry `-2` and `(3, 2)` entry `-1`. -/
theorem example413_printed_not_isLaplacianMap :
    jacobianMatrix (example413Printed 0 0 id (fun t ↦ 2 * t)) 0 2 3 = -2 ∧
      jacobianMatrix (example413Printed 0 0 id (fun t ↦ 2 * t)) 0 3 2 = -1 ∧
      ¬ IsLaplacianMap (example413Printed 0 0 id (fun t ↦ 2 * t)) := by
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1
  let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2
  let p3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 3
  let p4 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4
  have hd2 : HasFDerivAt (fun y : Fin 6 → ℝ ↦ example413Printed 0 0 id (fun t ↦ 2 * t) y 2)
      ((2 : ℝ) • (p2 - p1) + (2 : ℝ) • (p2 - p3)) 0 := by
    have hfn : (fun y : Fin 6 → ℝ ↦ example413Printed 0 0 id (fun t ↦ 2 * t) y 2) =
        fun y ↦ 2 * (y 2 - y 1) + 2 * (y 2 - y 3) := by
      ext y; simp [example413Printed]
    rw [hfn]
    exact (((p2.hasFDerivAt.sub p1.hasFDerivAt).const_mul 2).add
      ((p2.hasFDerivAt.sub p3.hasFDerivAt).const_mul 2))
  have hd3 : HasFDerivAt (fun y : Fin 6 → ℝ ↦ example413Printed 0 0 id (fun t ↦ 2 * t) y 3)
      ((p3 - p1) + (p3 - p2) + (2 : ℝ) • (p3 - p4)) 0 := by
    have hfn : (fun y : Fin 6 → ℝ ↦ example413Printed 0 0 id (fun t ↦ 2 * t) y 3) =
        fun y ↦ (y 3 - y 1) + (y 3 - y 2) + 2 * (y 3 - y 4) := by
      ext y; simp [example413Printed]
    rw [hfn]
    exact ((p3.hasFDerivAt.sub p1.hasFDerivAt).add (p3.hasFDerivAt.sub p2.hasFDerivAt)).add
      ((p3.hasFDerivAt.sub p4.hasFDerivAt).const_mul 2)
  have h23 : jacobianMatrix (example413Printed 0 0 id (fun t ↦ 2 * t)) 0 2 3 = -2 := by
    rw [jacobianMatrix_apply, hd2.fderiv]
    simp [p1, p2, p3]
  have h32 : jacobianMatrix (example413Printed 0 0 id (fun t ↦ 2 * t)) 0 3 2 = -1 := by
    rw [jacobianMatrix_apply, hd3.fderiv]
    simp [p1, p2, p3, p4]
  refine ⟨h23, h32, fun hlap ↦ ?_⟩
  have hsymm := (hlap.isSymm_jacobianMatrix 0).apply 3 2
  linarith

/-- Edge-coloring for the six-cell network of Example 4.13 (`false` = solid `θ` edges,
`true` = dashed `φ` edges). -/
def example413Color (i j : Fin 6) : Option Bool :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
      (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then
    some false
  else if (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
    some true
  else none

theorem example413Color_loopless (c : Fin 6) : example413Color c c = none := by
  fin_cases c <;> decide

private lemma example413Color_symm (c d : Fin 6) : example413Color c d = example413Color d c := by
  fin_cases c <;> fin_cases d <;> decide

/-- The six-cell nonhomogeneous bidirected coupled cell network with two edge classes:
`false` (`θ`-edges `{0,1}, {0,4}, {1,3}, {3,4}`) and
`true` (`φ`-edges `{0,5}, {4,5}, {1,2}, {2,3}`). -/
def example413Network : CoupledCellNetwork (Fin 6) :=
  CoupledCellNetwork.ofEdgeColoring example413Color example413Color_loopless

private noncomputable instance instFintypeExample413InputSet (c : Fin 6) :
    Fintype (example413Network.InputSet c) :=
  Fintype.ofFinite _

/-- `example413Network` is bidirected. -/
theorem isBidirected_example413Network : example413Network.IsBidirected :=
  CoupledCellNetwork.isBidirected_ofEdgeColoring example413Color example413Color_symm
    example413Color_loopless

/-- The input-equivalence classes of `example413Network` are `{0, 1, 3, 4}` (`{1, 2, 4, 5}` in
`1`-indexing) and `{2, 5}` (`{3, 6}` in `1`-indexing). -/
theorem example413Network_inputEquivRel_iff (c d : Fin 6) :
    example413Network.inputEquivRel.r c d ↔
      (c ∈ ({0, 1, 3, 4} : Finset (Fin 6)) ↔ d ∈ ({0, 1, 3, 4} : Finset (Fin 6))) := by
  classical
  constructor
  · rintro ⟨β⟩
    have hcard :
        (Finset.univ.filter fun u : Fin 6 ↦ (example413Color u c).isSome = true).card =
        (Finset.univ.filter fun u : Fin 6 ↦ (example413Color u d).isSome = true).card := by
      have heq := (example413Network.inputSetEquiv c).symm.trans
        (β.toEquiv.trans (example413Network.inputSetEquiv d))
      have hfc := Fintype.card_congr heq
      have hsub : ∀ x : Fin 6, Fintype.card {u : Fin 6 // example413Network.edge u x} =
          (Finset.univ.filter fun u : Fin 6 ↦ (example413Color u x).isSome = true).card := by
        intro x
        rw [Fintype.card_subtype]
        exact congrArg Finset.card (Finset.filter_congr fun u _ ↦ Iff.rfl)
      rw [hsub c, hsub d] at hfc
      exact hfc
    fin_cases c <;> fin_cases d <;> revert hcard <;> decide
  · intro hmem
    have hcounts : ∀ b : Bool,
        (Finset.univ.filter fun u : Fin 6 ↦ example413Color u c = some b).card =
        (Finset.univ.filter fun u : Fin 6 ↦ example413Color u d = some b).card := by
      intro b; fin_cases c <;> fin_cases d <;> cases b <;> revert hmem <;> decide
    let colorOf : ∀ x : Fin 6, example413Network.InputSet x → Option Bool :=
      fun x e ↦ example413Color e.1.1.1 x
    have hfib : ∀ z : Option Bool,
        Nonempty ({a : example413Network.InputSet c // colorOf c a = z} ≃
          {b : example413Network.InputSet d // colorOf d b = z}) := by
      rintro (_ | b)
      · have hnone : ∀ x : Fin 6,
            IsEmpty {a : example413Network.InputSet x // colorOf x a = none} := fun x ↦
          ⟨fun ⟨a, ha⟩ ↦ by
            have hs : (example413Color a.1.1.1 x).isSome = true := by
              change example413Network.edge a.1.1.1 x
              exact (example413Network.inputSetEquiv x a).2
            simp [colorOf] at ha; simp [ha] at hs⟩
        have := hnone c; have := hnone d; exact ⟨Equiv.equivOfIsEmpty _ _⟩
      · have hsub : ∀ x : Fin 6,
            {a : example413Network.InputSet x // colorOf x a = some b} ≃
              {u : Fin 6 // example413Color u x = some b} := fun x ↦
          { toFun := fun a ↦ ⟨a.1.1.1.1, a.2⟩
            invFun := fun u ↦
              ⟨⟨⟨(u.1, x), show example413Network.edge u.1 x by
                change (example413Color u.1 x).isSome = true; simp [u.2]⟩, rfl⟩, u.2⟩
            left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, rfl⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        have hfc : Fintype.card {u : Fin 6 // example413Color u c = some b} =
            Fintype.card {u : Fin 6 // example413Color u d = some b} := by
          simpa [Fintype.card_subtype] using hcounts b
        obtain ⟨e⟩ := Fintype.card_eq.mp hfc
        exact ⟨(hsub c).trans (e.trans (hsub d).symm)⟩
    let ψ := fun z ↦ (hfib z).some
    let eEquiv := Equiv.ofFiberEquiv ψ
    refine ⟨⟨eEquiv, fun a ↦ ?_⟩⟩
    have hmap := Equiv.ofFiberEquiv_map ψ a
    have ha_rel : example413Network.edgeRel.r (eEquiv a).1 a.1 ↔
        example413Color (eEquiv a).1.1.1 (eEquiv a).1.1.2 = example413Color a.1.1.1 a.1.1.2 :=
      Iff.rfl
    rw [ha_rel]
    have ha2 : a.1.1.2 = c := a.2
    have hea2 : (eEquiv a).1.1.2 = d := (eEquiv a).2
    rw [hea2, ha2]
    exact hmap

/-- `example413Network` is nonhomogeneous (`0` and `2` lie in distinct input classes). -/
theorem not_isHomogeneous_example413Network : ¬ example413Network.IsHomogeneous := by
  intro hhom
  have h02 : example413Network.inputEquivRel.r 0 2 := hhom 0 2
  rw [example413Network_inputEquivRel_iff] at h02
  revert h02; decide

/-- Repaired six-cell additive Laplacian map on `example413Network`, with fourth component
`f_4(x) = κ + θ(x_4 - x_2) + θ(x_4 - x_5) + φ(x_4 - x_3)`. -/
def example413Map (κ ℓ : ℝ) (θ φ : ℝ → ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![κ + θ (x 0 - x 1) + θ (x 0 - x 4) + φ (x 0 - x 5),
    κ + θ (x 1 - x 0) + θ (x 1 - x 3) + φ (x 1 - x 2),
    ℓ + φ (x 2 - x 1) + φ (x 2 - x 3),
    κ + θ (x 3 - x 1) + θ (x 3 - x 4) + φ (x 3 - x 2),
    κ + θ (x 4 - x 0) + θ (x 4 - x 3) + φ (x 4 - x 5),
    ℓ + φ (x 5 - x 0) + φ (x 5 - x 4)]

theorem example413Map_def (κ ℓ : ℝ) (θ φ : ℝ → ℝ) (x : Fin 6 → ℝ) :
    example413Map κ ℓ θ φ x =
      ![κ + θ (x 0 - x 1) + θ (x 0 - x 4) + φ (x 0 - x 5),
        κ + θ (x 1 - x 0) + θ (x 1 - x 3) + φ (x 1 - x 2),
        ℓ + φ (x 2 - x 1) + φ (x 2 - x 3),
        κ + θ (x 3 - x 1) + θ (x 3 - x 4) + φ (x 3 - x 2),
        κ + θ (x 4 - x 0) + θ (x 4 - x 3) + φ (x 4 - x 5),
        ℓ + φ (x 5 - x 0) + φ (x 5 - x 4)] := rfl

private noncomputable def example413Drift (κ ℓ : ℝ) :
    Quotient example413Network.inputEquivRel → ℝ :=
  Quotient.lift (fun c : Fin 6 ↦ if c ∈ ({0, 1, 3, 4} : Finset (Fin 6)) then κ else ℓ)
    fun c d hcd ↦ by simp [(example413Network_inputEquivRel_iff c d).mp hcd]

private noncomputable def example413EdgeCoupling (θ φ : ℝ → ℝ) :
    Quotient example413Network.edgeRel → ℝ → ℝ :=
  Quotient.lift
    (fun e : example413Network.Edge ↦
      match example413Color e.1.1 e.1.2 with
      | some false => fun u ↦ θ (-u)
      | _ => fun u ↦ φ (-u))
    fun e₁ e₂ h ↦ by
      have hc : example413Color e₁.1.1 e₁.1.2 = example413Color e₂.1.1 e₂.1.2 := h
      simp [hc]

private lemma example413Map_eq_sum
    (κ ℓ : ℝ) (θ φ : ℝ → ℝ) (x : Fin 6 → ℝ) (c : Fin 6) :
    example413Map κ ℓ θ φ x c =
      example413Drift κ ℓ (Quotient.mk example413Network.inputEquivRel c) +
        ∑ e : example413Network.InputSet c,
          example413EdgeCoupling θ φ
            (Quotient.mk example413Network.edgeRel e.1) (x e.1.1.1 - x c) := by
  classical
  have hsum :
      (∑ e : example413Network.InputSet c,
          example413EdgeCoupling θ φ
            (Quotient.mk example413Network.edgeRel e.1) (x e.1.1.1 - x c)) =
        ∑ d : Fin 6,
          match example413Color d c with
          | some false => θ (x c - x d)
          | some true => φ (x c - x d)
          | none => 0 := by
    let term : Fin 6 → ℝ := fun d ↦
      match example413Color d c with
      | some false => θ (x c - x d)
      | some true => φ (x c - x d)
      | none => 0
    have h1 :
        (∑ e : example413Network.InputSet c,
            example413EdgeCoupling θ φ (Quotient.mk example413Network.edgeRel e.1)
              (x e.1.1.1 - x c)) =
          ∑ d : {d : Fin 6 // example413Network.edge d c}, term d.1 :=
      Fintype.sum_equiv (example413Network.inputSetEquiv c) _ _ fun e ↦ by
        rcases e with ⟨⟨⟨d, c'⟩, hdc⟩, rfl⟩
        have hs : (example413Color d c').isSome = true := hdc
        have hlhs :
            example413EdgeCoupling θ φ (Quotient.mk example413Network.edgeRel ⟨(d, c'), hdc⟩)
              (x d - x c') =
              (match example413Color d c' with
              | some false => fun u ↦ θ (-u)
              | _ => fun u ↦ φ (-u)) (x d - x c') := rfl
        rw [hlhs]
        cases hc : example413Color d c' with
        | none => simp [hc] at hs
        | some b => cases b <;> simp [term, hc, neg_sub]
    have h2 : (∑ d : {d : Fin 6 // example413Network.edge d c}, term d.1) =
        ∑ d ∈ Finset.univ.filter (example413Network.edge · c), term d :=
      (Finset.sum_subtype (Finset.univ.filter (example413Network.edge · c)) (by simp) term).symm
    have h3 : (∑ d ∈ Finset.univ.filter (example413Network.edge · c), term d) =
        ∑ d : Fin 6, term d := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hedge : example413Network.edge d c
      · simp [hedge]
      · have hns : ¬ (example413Color d c).isSome = true := hedge
        cases hc : example413Color d c with
        | none => simp [hedge, term, hc]
        | some _ => simp [hc] at hns
    exact h1.trans (h2.trans h3)
  rw [hsum]
  fin_cases c <;>
    simp [example413Map, example413Drift, example413Color, Fin.sum_univ_six] <;> ring

/-- `example413Map κ ℓ θ φ` is `example413Network`-admissible for all `κ, ℓ, θ, φ`. -/
theorem isAdmissible_example413Map (κ ℓ : ℝ) (θ φ : ℝ → ℝ) :
    example413Network.IsAdmissible (example413Map κ ℓ θ φ) := by
  refine isAdmissible_of_inputEquiv_edgeRel_sum example413Network (example413Drift κ ℓ)
    (example413EdgeCoupling θ φ) (fun x c ↦ ?_)
  rw [example413Map_eq_sum]

/-- For any constants `κ, ℓ` and any odd $C^1$ coupling functions `θ, φ`, `example413Map κ ℓ θ φ`
is a Laplacian map with `example413Network`-additive structure. -/
theorem isLaplacianMap_and_hasAdditiveStructure_example413Map (κ ℓ : ℝ) {θ φ : ℝ → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hφ : ContDiff ℝ 1 φ)
    (hθ_odd : ∀ u, θ (-u) = -θ u) (hφ_odd : ∀ u, φ (-u) = -φ u) :
    IsLaplacianMap (example413Map κ ℓ θ φ) ∧
      example413Network.HasAdditiveStructure (example413Map κ ℓ θ φ) := by
  rw [isLaplacianMap_and_hasAdditiveStructure_iff isBidirected_example413Network
    (isAdmissible_example413Map κ ℓ θ φ)]
  refine ⟨example413Drift κ ℓ, example413EdgeCoupling θ φ, fun ξ ↦ ?_, fun ξ u ↦ ?_,
    fun x c ↦ ?_⟩
  · refine Quotient.inductionOn ξ fun e ↦ ?_
    change ContDiff ℝ 1 (match example413Color e.1.1 e.1.2 with
      | some false => fun u ↦ θ (-u)
      | _ => fun u ↦ φ (-u))
    cases example413Color e.1.1 e.1.2 with
    | none => exact hφ.comp contDiff_id.neg
    | some b => cases b
                · exact hθ.comp contDiff_id.neg
                · exact hφ.comp contDiff_id.neg
  · refine Quotient.inductionOn ξ fun e ↦ ?_
    have hlhs : example413EdgeCoupling θ φ (Quotient.mk example413Network.edgeRel e) (-u) =
        (match example413Color e.1.1 e.1.2 with
        | some false => fun v ↦ θ (-v)
        | _ => fun v ↦ φ (-v)) (-u) := rfl
    have hrhs : example413EdgeCoupling θ φ (Quotient.mk example413Network.edgeRel e) u =
        (match example413Color e.1.1 e.1.2 with
        | some false => fun v ↦ θ (-v)
        | _ => fun v ↦ φ (-v)) u := rfl
    change example413EdgeCoupling θ φ (Quotient.mk example413Network.edgeRel e) (-u) =
      -example413EdgeCoupling θ φ (Quotient.mk example413Network.edgeRel e) u
    rw [hlhs, hrhs]
    cases example413Color e.1.1 e.1.2 with
    | none => simp [hφ_odd]
    | some b => cases b <;> simp [hθ_odd, hφ_odd]
  · rw [example413Map_eq_sum]

/-- `example413Network` paired with `example413Map κ ℓ θ φ` forms a Laplacian network for all odd
$C^1$ functions `θ, φ`. -/
theorem isLaplacianNetwork_example413Map (κ ℓ : ℝ) {θ φ : ℝ → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hφ : ContDiff ℝ 1 φ)
    (hθ_odd : ∀ u, θ (-u) = -θ u) (hφ_odd : ∀ u, φ (-u) = -φ u) :
    example413Network.IsLaplacianNetwork (example413Map κ ℓ θ φ) :=
  ⟨isBidirected_example413Network, isAdmissible_example413Map κ ℓ θ φ,
    (isLaplacianMap_and_hasAdditiveStructure_example413Map κ ℓ hθ hφ hθ_odd hφ_odd).1⟩

end AdditiveStructure

end Papers.arxiv_2308_09097
