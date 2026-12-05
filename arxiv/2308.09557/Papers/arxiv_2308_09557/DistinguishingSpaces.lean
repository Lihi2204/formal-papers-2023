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

public import Papers.arxiv_2308_09557.KnownIdeals
public import Papers.arxiv_2308_09557.RealSubspaces

/-!
# Section 9 of `arXiv:2308.09557v1`: Distinguishing Spaces Between Convergence Classes

Formalization of Section 9 (`paper.tex:2383-2438`) of Rafał Filipów and Adam Kwela,
*Spaces not distinguishing ideal pointwise and $\sigma$-uniform convergence*
(`arXiv:2308.09557v1`):

1. **Bijective index invariance (`Order.Ideal.mapEquiv`)**: `idealTendstoZero_mapEquiv_iff`,
   `tendstoIdealPointwise_mapEquiv_iff`, `tendstoIdealUniform_mapEquiv_iff`,
   `tendstoIdealUniformOn_mapEquiv_iff`, `tendstoIdealSigmaUniform_mapEquiv_iff`,
   `tendstoIdealQuasiNormal_mapEquiv_iff`, `inConvClass_mapEquiv_iff`, and
   `inConvClass_mapEquiv_*_iff`.
2. **Countable-index separation (`paper.tex:2387-2389`)**:
   `exists_real_subspace_separating_*_of_{equiv,countable}` and
   `bSigmaOne_le_boundingNumber_of_countable` for countable infinite index types `ι : Type`
   (including `Order.Ideal.soleckiOmega`).
3. **Proposition 9.1 (`paper.tex:2389-2428`)**:
   - `prop_distinguishing_p_sigma_u_of_addNull_lt_b` (`(1)(a)`): under
     `Cardinal.addLebesgueNull < Cardinal.boundingNumber` (via `thm_known_ideals_density`).
   - `prop_distinguishing_p_qn_of_aleph_one_lt_b` (`(1)(b)`): under standard Lean axioms and
     `Cardinal.aleph 1 < Cardinal.boundingNumber`, directly on `Order.Ideal.soleckiIdeal`.
   - `prop_distinguishing_qn_sigma_u` (`(2)`): under standard Lean axioms.
   - `prop_distinguishing_between_spaces`: bundled Proposition 9.1.
4. **Limitation remark (`paper.tex:2431-2432`)**: `not_bSigmaOne_lt_of_eq_boundingNumber` and
   `not_bSigmaOne_finite_lt` (under standard Lean axioms).

## Open problem (Question 9.3, `paper.tex:2435-2437`)

*Do there exist a normal space $X$ and an ideal $\mathcal{I}$ such that
$X \in (\mathcal{I}\text{-p}, \mathcal{I}\text{-}\sigma\text{-u})$ but
$X \notin (\mathrm{Fin}\text{-p}, \mathrm{Fin}\text{-}\sigma\text{-u})$?*

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`), Section 9
(`paper.tex:2383-2438`).
-/

public section

namespace Papers.arxiv_2308_09557

open Filter Function Order PaperLib Set
open scoped Cardinal Topology

/-! ### 1. Bijective Index Invariance (`Order.Ideal.mapEquiv`) -/

section MapEquivInvariance

/-- Pushforward invariance of `IdealTendstoZero` along `e : ι₁ ≃ ι₂`. -/
theorem idealTendstoZero_mapEquiv_iff {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (I : Order.Ideal (Set ι₁)) (a : ι₂ → ℝ) :
    IdealTendstoZero (I.mapEquiv e) a ↔ IdealTendstoZero I (a ∘ e) := by
  simp only [idealTendstoZero_iff, Order.Ideal.mem_mapEquiv_iff]
  rfl

/-- Pushforward invariance of `TendstoIdealPointwise` along `e : ι₁ ≃ ι₂`. -/
theorem tendstoIdealPointwise_mapEquiv_iff {ι₁ ι₂ X : Type*} (e : ι₁ ≃ ι₂)
    (I : Order.Ideal (Set ι₁)) (f : ι₂ → X → ℝ) :
    TendstoIdealPointwise (I.mapEquiv e) f ↔
      TendstoIdealPointwise I (fun i x ↦ f (e i) x) := by
  simp only [tendstoIdealPointwise_iff, Order.Ideal.mem_mapEquiv_iff]
  rfl

/-- Pushforward invariance of `TendstoIdealUniform` along `e : ι₁ ≃ ι₂`. -/
theorem tendstoIdealUniform_mapEquiv_iff {ι₁ ι₂ X : Type*} (e : ι₁ ≃ ι₂)
    (I : Order.Ideal (Set ι₁)) (f : ι₂ → X → ℝ) :
    TendstoIdealUniform (I.mapEquiv e) f ↔
      TendstoIdealUniform I (fun i x ↦ f (e i) x) := by
  simp only [tendstoIdealUniform_iff, Order.Ideal.mem_mapEquiv_iff]
  rfl

/-- Pushforward invariance of `TendstoIdealUniformOn` along `e : ι₁ ≃ ι₂`. -/
theorem tendstoIdealUniformOn_mapEquiv_iff {ι₁ ι₂ X : Type*} (e : ι₁ ≃ ι₂)
    (I : Order.Ideal (Set ι₁)) (f : ι₂ → X → ℝ) (S : Set X) :
    TendstoIdealUniformOn (I.mapEquiv e) f S ↔
      TendstoIdealUniformOn I (fun i x ↦ f (e i) x) S := by
  simp only [tendstoIdealUniformOn_iff, Order.Ideal.mem_mapEquiv_iff]
  rfl

/-- Pushforward invariance of `TendstoIdealSigmaUniform` along `e : ι₁ ≃ ι₂`. -/
theorem tendstoIdealSigmaUniform_mapEquiv_iff {ι₁ ι₂ X : Type*} (e : ι₁ ≃ ι₂)
    (I : Order.Ideal (Set ι₁)) (f : ι₂ → X → ℝ) :
    TendstoIdealSigmaUniform (I.mapEquiv e) f ↔
      TendstoIdealSigmaUniform I (fun i x ↦ f (e i) x) := by
  simp only [tendstoIdealSigmaUniform_def, tendstoIdealUniformOn_mapEquiv_iff]

/-- Pushforward invariance of `TendstoIdealQuasiNormal` along `e : ι₁ ≃ ι₂`. -/
theorem tendstoIdealQuasiNormal_mapEquiv_iff {ι₁ ι₂ X : Type*} (e : ι₁ ≃ ι₂)
    (I : Order.Ideal (Set ι₁)) (f : ι₂ → X → ℝ) :
    TendstoIdealQuasiNormal (I.mapEquiv e) f ↔
      TendstoIdealQuasiNormal I (fun i x ↦ f (e i) x) := by
  simp only [tendstoIdealQuasiNormal_iff]
  constructor
  · rintro ⟨ε, hpos, hlim, hdom⟩
    refine ⟨ε ∘ e, fun i ↦ hpos (e i), (idealTendstoZero_mapEquiv_iff e I ε).mp hlim,
      fun x ↦ Order.Ideal.mem_mapEquiv_iff.mp (hdom x)⟩
  · rintro ⟨ε, hpos, hlim, hdom⟩
    refine ⟨ε ∘ e.symm, fun j ↦ hpos (e.symm j), ?_, fun x ↦ ?_⟩
    · rw [idealTendstoZero_mapEquiv_iff]
      have heq : (ε ∘ e.symm) ∘ e = ε := funext fun i ↦ congrArg ε (e.symm_apply_apply i)
      rwa [heq]
    · rw [Order.Ideal.mem_mapEquiv_iff]
      have heq :
          e ⁻¹' {j : ι₂ | |f j x| ≥ (ε ∘ e.symm) j} = {i : ι₁ | |f (e i) x| ≥ ε i} := by
        ext i; simp [Function.comp_apply]
      exact heq ▸ hdom x

/-- General invariance of `InConvClass` under reindexing along `e : ι₁ ≃ ι₂`. -/
theorem inConvClass_mapEquiv_iff {ι₁ ι₂ X : Type*} [TopologicalSpace X] (e : ι₁ ≃ ι₂)
    {α₁ β₁ : (ι₁ → X → ℝ) → Prop} {α₂ β₂ : (ι₂ → X → ℝ) → Prop}
    (hα : ∀ f : ι₂ → X → ℝ, α₂ f ↔ α₁ (fun i x ↦ f (e i) x))
    (hβ : ∀ f : ι₂ → X → ℝ, β₂ f ↔ β₁ (fun i x ↦ f (e i) x)) :
    InConvClass X α₂ β₂ ↔ InConvClass X α₁ β₁ := by
  simp only [inConvClass_iff]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h f hf ↦ ?_⟩
  · have hfg := h (fun j x ↦ g (e.symm j) x) (fun j ↦ hg (e.symm j))
    rw [hα, hβ] at hfg
    simpa only [e.symm_apply_apply] using hfg
  · rw [hα, hβ]
    exact h (fun i x ↦ f (e i) x) (fun i ↦ hf (e i))

/-- Invariance of `(I-p, I-σ-u)` membership under `Order.Ideal.mapEquiv`. -/
theorem inConvClass_mapEquiv_pointwise_sigmaUniform_iff {ι₁ ι₂ X : Type*} [TopologicalSpace X]
    (e : ι₁ ≃ ι₂) (I : Order.Ideal (Set ι₁)) :
    InConvClass X (TendstoIdealPointwise (I.mapEquiv e))
      (TendstoIdealSigmaUniform (I.mapEquiv e)) ↔
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) :=
  inConvClass_mapEquiv_iff e
    (tendstoIdealPointwise_mapEquiv_iff e I)
    (tendstoIdealSigmaUniform_mapEquiv_iff e I)

/-- Invariance of `(I-p, I-qn)` membership under `Order.Ideal.mapEquiv`. -/
theorem inConvClass_mapEquiv_pointwise_quasiNormal_iff {ι₁ ι₂ X : Type*} [TopologicalSpace X]
    (e : ι₁ ≃ ι₂) (I : Order.Ideal (Set ι₁)) :
    InConvClass X (TendstoIdealPointwise (I.mapEquiv e))
      (TendstoIdealQuasiNormal (I.mapEquiv e)) ↔
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) :=
  inConvClass_mapEquiv_iff e
    (tendstoIdealPointwise_mapEquiv_iff e I)
    (tendstoIdealQuasiNormal_mapEquiv_iff e I)

/-- Invariance of `(I-qn, I-σ-u)` membership under `Order.Ideal.mapEquiv`. -/
theorem inConvClass_mapEquiv_quasiNormal_sigmaUniform_iff {ι₁ ι₂ X : Type*}
    [TopologicalSpace X] (e : ι₁ ≃ ι₂) (I : Order.Ideal (Set ι₁)) :
    InConvClass X (TendstoIdealQuasiNormal (I.mapEquiv e))
      (TendstoIdealSigmaUniform (I.mapEquiv e)) ↔
      InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) :=
  inConvClass_mapEquiv_iff e
    (tendstoIdealQuasiNormal_mapEquiv_iff e I)
    (tendstoIdealSigmaUniform_mapEquiv_iff e I)

end MapEquivInvariance

/-! ### 2. Separation on Countable Infinite Index Types (`paper.tex:2387-2389`) -/

section GeneralSeparation

private lemma equiv_nat_nonempty (ι : Type) [Countable ι] [Infinite ι] : Nonempty (ι ≃ ℕ) := by
  have henc : Encodable ι := Encodable.ofCountable ι
  let _ : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
  exact ⟨Denumerable.eqv ι⟩

/-- Real-subspace separation for `(I-p, I-σ-u)` vs `(J-p, J-σ-u)` via bijections to `ℕ`. -/
theorem exists_real_subspace_separating_pointwise_sigmaUniform_of_equiv
    {ι₁ ι₂ : Type} (e₁ : ι₁ ≃ ℕ) (e₂ : ι₂ ≃ ℕ)
    {I : Order.Ideal (Set ι₁)} {J : Order.Ideal (Set ι₂)} [hI : I.IsFree] [hJ : J.IsFree]
    (h : bSigmaOne J < bSigmaOne I) :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) ∧
      ¬ InConvClass X (TendstoIdealPointwise J) (TendstoIdealSigmaUniform J) := by
  have : (I.mapEquiv e₁).IsFree := hI.mapEquiv e₁
  have : (J.mapEquiv e₂).IsFree := hJ.mapEquiv e₂
  rw [← bSigmaOne_mapEquiv e₁ I, ← bSigmaOne_mapEquiv e₂ J] at h
  obtain ⟨X, hXI, hXJ⟩ := exists_real_subspace_separating_pointwise_sigmaUniform h
  exact ⟨X, (inConvClass_mapEquiv_pointwise_sigmaUniform_iff e₁ I).mp hXI,
    (inConvClass_mapEquiv_pointwise_sigmaUniform_iff e₂ J).not.mp hXJ⟩

/-- Real-subspace separation for `(I-p, I-σ-u)` vs `(J-p, J-σ-u)` on countable infinite types. -/
theorem exists_real_subspace_separating_pointwise_sigmaUniform_of_countable
    {ι₁ ι₂ : Type} {I : Order.Ideal (Set ι₁)} {J : Order.Ideal (Set ι₂)}
    (h : bSigmaOne J < bSigmaOne I)
    [Countable ι₁] [Infinite ι₁] [Countable ι₂] [Infinite ι₂] [I.IsFree] [J.IsFree] :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) ∧
      ¬ InConvClass X (TendstoIdealPointwise J) (TendstoIdealSigmaUniform J) := by
  obtain ⟨e₁⟩ := equiv_nat_nonempty ι₁
  obtain ⟨e₂⟩ := equiv_nat_nonempty ι₂
  exact exists_real_subspace_separating_pointwise_sigmaUniform_of_equiv e₁ e₂ h

/-- Real-subspace separation for `(I-p, I-qn)` vs `(J-p, J-qn)` via bijections to `ℕ`. -/
theorem exists_real_subspace_separating_pointwise_quasiNormal_of_equiv
    {ι₁ ι₂ : Type} (e₁ : ι₁ ≃ ℕ) (e₂ : ι₂ ≃ ℕ)
    {I : Order.Ideal (Set ι₁)} {J : Order.Ideal (Set ι₂)} [hJ : J.IsFree]
    (h : bSubSOne J < bSubSOne I) :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) ∧
      ¬ InConvClass X (TendstoIdealPointwise J) (TendstoIdealQuasiNormal J) := by
  have : (J.mapEquiv e₂).IsFree := hJ.mapEquiv e₂
  rw [← bSubSOne_mapEquiv e₁ I, ← bSubSOne_mapEquiv e₂ J] at h
  obtain ⟨X, hXI, hXJ⟩ := exists_real_subspace_separating_pointwise_quasiNormal h
  exact ⟨X, (inConvClass_mapEquiv_pointwise_quasiNormal_iff e₁ I).mp hXI,
    (inConvClass_mapEquiv_pointwise_quasiNormal_iff e₂ J).not.mp hXJ⟩

/-- Real-subspace separation for `(I-p, I-qn)` vs `(J-p, J-qn)` on countable infinite types. -/
theorem exists_real_subspace_separating_pointwise_quasiNormal_of_countable
    {ι₁ ι₂ : Type} {I : Order.Ideal (Set ι₁)} {J : Order.Ideal (Set ι₂)}
    (h : bSubSOne J < bSubSOne I)
    [Countable ι₁] [Infinite ι₁] [Countable ι₂] [Infinite ι₂] [J.IsFree] :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealPointwise I) (TendstoIdealQuasiNormal I) ∧
      ¬ InConvClass X (TendstoIdealPointwise J) (TendstoIdealQuasiNormal J) := by
  obtain ⟨e₁⟩ := equiv_nat_nonempty ι₁
  obtain ⟨e₂⟩ := equiv_nat_nonempty ι₂
  exact exists_real_subspace_separating_pointwise_quasiNormal_of_equiv e₁ e₂ h

/-- Real-subspace separation for `(I-qn, I-σ-u)` vs `(J-qn, J-σ-u)` via bijections to `ℕ`. -/
theorem exists_real_subspace_separating_quasiNormal_sigmaUniform_of_equiv
    {ι₁ ι₂ : Type} (e₁ : ι₁ ≃ ℕ) (e₂ : ι₂ ≃ ℕ)
    {I : Order.Ideal (Set ι₁)} {J : Order.Ideal (Set ι₂)} [hI : I.IsFree] [hJ : J.IsFree]
    (h : addOmegaOne J < addOmegaOne I) :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) ∧
      ¬ InConvClass X (TendstoIdealQuasiNormal J) (TendstoIdealSigmaUniform J) := by
  have : (I.mapEquiv e₁).IsFree := hI.mapEquiv e₁
  have : (J.mapEquiv e₂).IsFree := hJ.mapEquiv e₂
  rw [← addOmegaOne_mapEquiv e₁ I, ← addOmegaOne_mapEquiv e₂ J] at h
  obtain ⟨X, hXI, hXJ⟩ := exists_real_subspace_separating_quasiNormal_sigmaUniform h
  exact ⟨X, (inConvClass_mapEquiv_quasiNormal_sigmaUniform_iff e₁ I).mp hXI,
    (inConvClass_mapEquiv_quasiNormal_sigmaUniform_iff e₂ J).not.mp hXJ⟩

/-- Real-subspace separation for `(I-qn, I-σ-u)` vs `(J-qn, J-σ-u)` on countable infinite
types. -/
theorem exists_real_subspace_separating_quasiNormal_sigmaUniform_of_countable
    {ι₁ ι₂ : Type} {I : Order.Ideal (Set ι₁)} {J : Order.Ideal (Set ι₂)}
    (h : addOmegaOne J < addOmegaOne I)
    [Countable ι₁] [Infinite ι₁] [Countable ι₂] [Infinite ι₂] [I.IsFree] [J.IsFree] :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealQuasiNormal I) (TendstoIdealSigmaUniform I) ∧
      ¬ InConvClass X (TendstoIdealQuasiNormal J) (TendstoIdealSigmaUniform J) := by
  obtain ⟨e₁⟩ := equiv_nat_nonempty ι₁
  obtain ⟨e₂⟩ := equiv_nat_nonempty ι₂
  exact exists_real_subspace_separating_quasiNormal_sigmaUniform_of_equiv e₁ e₂ h

/-- Upper bound $\mathfrak{b}_\sigma(\mathcal{I}) \le \mathfrak{b}$ for any free ideal
$\mathcal{I}$ on a countable infinite type `ι : Type`. -/
theorem bSigmaOne_le_boundingNumber_of_countable {ι : Type} [Countable ι] [Infinite ι]
    (I : Order.Ideal (Set ι)) [hI : I.IsFree] :
    bSigmaOne I ≤ (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  obtain ⟨e⟩ := equiv_nat_nonempty ι
  have : (I.mapEquiv e).IsFree := hI.mapEquiv e
  rw [← bSigmaOne_mapEquiv e I]
  exact (cor_bounds_for_bSigmaOne (I.mapEquiv e)).2.2

end GeneralSeparation

/-! ### 3. Proposition 9.1 and Limitation Remark (`paper.tex:2389-2432`) -/

section Proposition91AndRemark

/-- **Proposition 9.1(1)(a)** (`paper.tex:2397-2398, 2413-2417`): under
`Cardinal.addLebesgueNull < Cardinal.boundingNumber` ($\mathrm{add}(\mathcal{N}) < \mathfrak{b}$),
there is $X \subseteq \mathbb{R}$ in $(\mathrm{Fin}\text{-p}, \mathrm{Fin}\text{-}\sigma\text{-u})$
outside $(\mathcal{I}_d\text{-p}, \mathcal{I}_d\text{-}\sigma\text{-u})$. -/
theorem prop_distinguishing_p_sigma_u_of_addNull_lt_b
    (h : Cardinal.addLebesgueNull < Cardinal.boundingNumber) :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealPointwise (Order.Ideal.finite ℕ))
        (TendstoIdealSigmaUniform (Order.Ideal.finite ℕ)) ∧
      ¬ InConvClass X (TendstoIdealPointwise Order.Ideal.asymptoticDensityIdeal)
        (TendstoIdealSigmaUniform Order.Ideal.asymptoticDensityIdeal) := by
  have hFinFree : (Order.Ideal.finite ℕ).IsFree := Order.Ideal.isFree_finite_nat
  have hIdFree : Order.Ideal.asymptoticDensityIdeal.IsFree :=
    Order.Ideal.isFree_asymptoticDensityIdeal
  have hlt : bSigmaOne Order.Ideal.asymptoticDensityIdeal <
      bSigmaOne (Order.Ideal.finite ℕ) := by
    rw [thm_known_ideals_density.1, thm_known_ideals_finite.1, WithTop.coe_lt_coe]
    exact h
  exact exists_real_subspace_separating_pointwise_sigmaUniform hlt

/-- **Proposition 9.1(1)(b)** (`paper.tex:2401-2402, 2419-2423`): under standard Lean axioms and
`Cardinal.aleph 1 < Cardinal.boundingNumber` ($\aleph_1 < \mathfrak{b}$), there is
$X \subseteq \mathbb{R}$ in $(\mathrm{Fin}\text{-p}, \mathrm{Fin}\text{-qn})$ outside
$(\mathcal{S}\text{-p}, \mathcal{S}\text{-qn})$, directly on `Order.Ideal.soleckiIdeal`. -/
theorem prop_distinguishing_p_qn_of_aleph_one_lt_b
    (h : Cardinal.aleph 1 < Cardinal.boundingNumber) :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealPointwise (Order.Ideal.finite ℕ))
        (TendstoIdealQuasiNormal (Order.Ideal.finite ℕ)) ∧
      ¬ InConvClass X (TendstoIdealPointwise Order.Ideal.soleckiIdeal)
        (TendstoIdealQuasiNormal Order.Ideal.soleckiIdeal) := by
  have hSFree : Order.Ideal.soleckiIdeal.IsFree := Order.Ideal.isFree_soleckiIdeal
  have hlt : bSubSOne Order.Ideal.soleckiIdeal < bSubSOne (Order.Ideal.finite ℕ) := by
    rw [bSubSOne_soleckiIdeal_eq_aleph_one, thm_known_ideals_finite.2.1, WithTop.coe_lt_coe]
    exact h
  exact exists_real_subspace_separating_pointwise_quasiNormal_of_countable hlt

/-- **Proposition 9.1(2)** (`paper.tex:2406-2407, 2425-2427`): under standard Lean axioms, there
is $X \subseteq \mathbb{R}$ in $(\mathrm{Fin}\text{-qn}, \mathrm{Fin}\text{-}\sigma\text{-u})$
outside $(\mathcal{I}_d\text{-qn}, \mathcal{I}_d\text{-}\sigma\text{-u})$ (proved via
$\mathrm{add}_\omega(\mathcal{I}_d) < \infty = \mathrm{add}_\omega(\mathrm{Fin})$). -/
theorem prop_distinguishing_qn_sigma_u :
    ∃ X : Set ℝ,
      InConvClass X (TendstoIdealQuasiNormal (Order.Ideal.finite ℕ))
        (TendstoIdealSigmaUniform (Order.Ideal.finite ℕ)) ∧
      ¬ InConvClass X (TendstoIdealQuasiNormal Order.Ideal.asymptoticDensityIdeal)
        (TendstoIdealSigmaUniform Order.Ideal.asymptoticDensityIdeal) := by
  have hFinFree : (Order.Ideal.finite ℕ).IsFree := Order.Ideal.isFree_finite_nat
  have hIdFree : Order.Ideal.asymptoticDensityIdeal.IsFree :=
    Order.Ideal.isFree_asymptoticDensityIdeal
  have hlt :
      addOmegaOne Order.Ideal.asymptoticDensityIdeal < addOmegaOne (Order.Ideal.finite ℕ) := by
    rw [thm_known_ideals_finite.2.2.2, addOmegaOne_lt_top_iff_not_isCountablyGenerated]
    exact Order.Ideal.not_isCountablyGenerated_asymptoticDensityIdeal
  exact exists_real_subspace_separating_quasiNormal_sigmaUniform hlt

/-- **Proposition 9.1 (bundled)** (`paper.tex:2389-2428`): combined statement of (1)(a), (1)(b),
and (2). -/
theorem prop_distinguishing_between_spaces :
    (Cardinal.addLebesgueNull < Cardinal.boundingNumber →
      ∃ X : Set ℝ,
        InConvClass X (TendstoIdealPointwise (Order.Ideal.finite ℕ))
          (TendstoIdealSigmaUniform (Order.Ideal.finite ℕ)) ∧
        ¬ InConvClass X (TendstoIdealPointwise Order.Ideal.asymptoticDensityIdeal)
          (TendstoIdealSigmaUniform Order.Ideal.asymptoticDensityIdeal)) ∧
    (Cardinal.aleph 1 < Cardinal.boundingNumber →
      ∃ X : Set ℝ,
        InConvClass X (TendstoIdealPointwise (Order.Ideal.finite ℕ))
          (TendstoIdealQuasiNormal (Order.Ideal.finite ℕ)) ∧
        ¬ InConvClass X (TendstoIdealPointwise Order.Ideal.soleckiIdeal)
          (TendstoIdealQuasiNormal Order.Ideal.soleckiIdeal)) ∧
    (∃ X : Set ℝ,
      InConvClass X (TendstoIdealQuasiNormal (Order.Ideal.finite ℕ))
        (TendstoIdealSigmaUniform (Order.Ideal.finite ℕ)) ∧
      ¬ InConvClass X (TendstoIdealQuasiNormal Order.Ideal.asymptoticDensityIdeal)
        (TendstoIdealSigmaUniform Order.Ideal.asymptoticDensityIdeal)) :=
  ⟨prop_distinguishing_p_sigma_u_of_addNull_lt_b,
   prop_distinguishing_p_qn_of_aleph_one_lt_b,
   prop_distinguishing_qn_sigma_u⟩

/-- **Limitation remark** (`paper.tex:2431-2432`): under standard Lean axioms, if
$\mathfrak{b}_\sigma(\mathcal{J}) = \mathfrak{b}$, then no free ideal $\mathcal{I}$ on a
countable infinite type satisfies $\mathfrak{b}_\sigma(\mathcal{J}) <
\mathfrak{b}_\sigma(\mathcal{I})$. -/
theorem not_bSigmaOne_lt_of_eq_boundingNumber
    {ι₁ ι₂ : Type} [Countable ι₁] [Infinite ι₁] {J : Order.Ideal (Set ι₂)}
    (hJ : bSigmaOne J = (Cardinal.boundingNumber : WithTop Cardinal.{0}))
    (I : Order.Ideal (Set ι₁)) [I.IsFree] :
    ¬ bSigmaOne J < bSigmaOne I :=
  not_lt_of_ge ((bSigmaOne_le_boundingNumber_of_countable I).trans_eq hJ.symm)

/-- **Limitation remark for $\mathrm{Fin}$** (`paper.tex:2431-2432`): under standard Lean axioms,
since $\mathfrak{b}_\sigma(\mathrm{Fin}) = \mathfrak{b}$, no free ideal $\mathcal{I}$ on a
countable infinite type satisfies $\mathfrak{b}_\sigma(\mathrm{Fin}) <
\mathfrak{b}_\sigma(\mathcal{I})$. -/
theorem not_bSigmaOne_finite_lt {ι : Type} [Countable ι] [Infinite ι]
    (I : Order.Ideal (Set ι)) [I.IsFree] :
    ¬ bSigmaOne (Order.Ideal.finite ℕ) < bSigmaOne I :=
  not_bSigmaOne_lt_of_eq_boundingNumber thm_known_ideals_finite.1 I

end Proposition91AndRemark

end Papers.arxiv_2308_09557
