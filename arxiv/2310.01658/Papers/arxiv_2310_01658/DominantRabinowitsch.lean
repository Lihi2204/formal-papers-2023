module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01658.TranscendenceConjectures

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Dominant Coordinate Projection and Rabinowitsch Reduction for the Gamma Graph

This module formalizes the coordinate-projection dimension characterizations and Rabinowitsch's
trick from Section 4 of Sebastian Eterović and Adele Padgett, *Some equations involving the gamma
function*, `arXiv:2310.01658` (`transAMS.tex`), under standard Lean
axioms, building on `firstProj`, `affineDim`, and `gammaGraphSet` from
`Papers.«arxiv-2310.01658».TranscendenceConjectures`:

1. **Coordinate inclusion and graph witnesses**: `Papers.«arxiv-2310.01658».inclX`,
   `Papers.«arxiv-2310.01658».aeval_inclX`,
   `Papers.«arxiv-2310.01658».exists_mem_gammaGraphSet_finTwo`, and
   `Papers.«arxiv-2310.01658».exists_notMem_gammaGraphSet_finTwo`.
2. **Dominant projection equivalence**:
   `Papers.«arxiv-2310.01658».zariskiClosure_firstProj_eq_univ_iff_affineDim` and
   `Papers.«arxiv-2310.01658».zariskiClosure_firstProj_zeroLocus_eq_univ_iff_comap_eq_bot`,
   identifying Zariski density of $\pi_1(V)$ in $\mathbb{C}^n$ with $\dim \pi_1(V) = n$ and, for a
   prime ideal $P$, with $P \cap \mathbb{C}[X_1, \dots, X_n] = (0)$.
3. **Rabinowitsch's trick**:
   `Papers.«arxiv-2310.01658».zariskiDense_inter_gammaGraph_of_forall_nonempty`, upgrading nonempty
   intersection $V \cap \mathrm{graph}(\Gamma) \ne \emptyset$ across all dimensions $m \ge 1$ to
   Zariski density of $V \cap \mathrm{graph}(\Gamma)$ in $V$.

## Main declarations

- `Papers.«arxiv-2310.01658».inclX`, `Papers.«arxiv-2310.01658».aeval_inclX`
- `Papers.«arxiv-2310.01658».exists_mem_gammaGraphSet_finTwo`,
  `Papers.«arxiv-2310.01658».exists_notMem_gammaGraphSet_finTwo`
- `Papers.«arxiv-2310.01658».zariskiClosure_firstProj_eq_univ_iff_affineDim`
- `Papers.«arxiv-2310.01658».zariskiClosure_firstProj_zeroLocus_eq_univ_iff_comap_eq_bot`
- `Papers.«arxiv-2310.01658».zariskiDense_inter_gammaGraph_of_forall_nonempty`

## Source correspondence

In `transAMS.tex`:
- Theorem 1.1 (`\label{thm:ecforgamma}`, lines 106–109): dominant projection characterization
  $\dim \pi_1(V) = n$ via `zariskiClosure_firstProj_eq_univ_iff_affineDim` and
  `zariskiClosure_firstProj_zeroLocus_eq_univ_iff_comap_eq_bot`.
- Section 4.2, Proof of Theorem 1.1 (lines 1106–1114): Rabinowitsch's trick via
  `zariskiDense_inter_gammaGraph_of_forall_nonempty`.

## Formalization notes

- In `transAMS.tex`, "algebraic variety" follows the convention of an irreducible algebraic set
  (prime vanishing ideal $P$), which is used both in the hyperplane-section reduction and in
  Rabinowitsch's trick (for the reducible union $\{Y = 0\} \cup \{X = 1\} \subseteq \mathbb{C}^2$,
  there are no global constant coordinates and $\pi_1(V) = \mathbb{C}$, while
  $V \cap \mathrm{graph}(\Gamma) = \{(1, 1)\}$).
-/

public section

namespace Papers.arxiv_2310_01658

open Complex MvPolynomial Polynomial Set

/-! ### 1. Coordinate Inclusion and Gamma-Graph Witnesses -/

section Projections

/-- Inclusion of `MvPolynomial (Fin n) ℂ` into `MvPolynomial (Fin n ⊕ Fin n) ℂ` as the first $n$
coordinate variables $X_1, \dots, X_n$. -/
noncomputable def inclX (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.rename Sum.inl

theorem inclX_def (n : ℕ) :
    inclX n = (MvPolynomial.rename Sum.inl :
      MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ) := by rfl

@[simp, grind =]
theorem inclX_X (n : ℕ) (i : Fin n) : inclX n (X i) = X (Sum.inl i) :=
  MvPolynomial.rename_X Sum.inl i

/-- Evaluating `inclX n f` at $p : \mathrm{Fin}\,n \oplus \mathrm{Fin}\,n \to \mathbb{C}$ agrees
with evaluating $f$ at `firstProj p`. -/
@[simp, grind =]
theorem aeval_inclX (n : ℕ) (p : Fin n ⊕ Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval p (inclX n f) = MvPolynomial.aeval (firstProj p) f := by
  rw [inclX_def, MvPolynomial.aeval_rename]
  rfl

/-- Concrete witness that `gammaGraphSet 2` is nonempty. -/
theorem exists_mem_gammaGraphSet_finTwo :
    ∃ p : Fin 2 ⊕ Fin 2 → ℂ, p ∈ gammaGraphSet 2 := by
  refine ⟨Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 1), fun _ m h ↦ ?_, fun _ ↦ ?_⟩
  · have hre := congrArg Complex.re h
    simp only [Sum.elim_inl, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · simp [Complex.Gamma_one]

/-- Concrete witness that `gammaGraphSet 2` is a proper subset of $\mathbb{C}^4$. -/
theorem exists_notMem_gammaGraphSet_finTwo :
    ∃ p : Fin 2 ⊕ Fin 2 → ℂ, p ∉ gammaGraphSet 2 :=
  ⟨fun _ ↦ 0, fun h ↦ h.1 0 0 (by simp)⟩

end Projections

/-! ### 2. Equivalence of Dominant Projection and Affine Krull Dimension $n$ -/

section DominantEquiv

private lemma vanishingIdeal_univ_eq_bot (n : ℕ) :
    MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Fin n → ℂ)) = ⊥ := by
  have hpi := MvPolynomial.vanishingIdeal_pi_eq_bot (k := ℂ) (K := ℂ)
    (s := fun _ : Fin n ↦ (Set.univ : Set ℂ)) (fun _ ↦ Set.infinite_univ)
  have huniv : Set.univ.pi (fun _ : Fin n ↦ (Set.univ : Set ℂ)) = Set.univ := by ext x; simp
  rwa [huniv] at hpi

/-- For a subset $V \subseteq \mathbb{C}^{2n}$, Zariski density of its first-coordinate projection
`firstProj '' V` in $\mathbb{C}^n$ is equivalent to `affineDim (firstProj '' V) = n`. -/
theorem zariskiClosure_firstProj_eq_univ_iff_affineDim {n : ℕ}
    (V : Set (Fin n ⊕ Fin n → ℂ)) :
    MvPolynomial.zariskiClosure ℂ (firstProj '' V) = Set.univ ↔
      affineDim (firstProj '' V) = (n : WithBot ℕ∞) := by
  rw [affineDim_def]
  set I := MvPolynomial.vanishingIdeal ℂ (firstProj '' V) with hI_def
  constructor
  · intro hdense
    have hI : I = ⊥ := by
      have h1 := congrArg (MvPolynomial.vanishingIdeal ℂ) hdense
      rw [MvPolynomial.vanishingIdeal_zariskiClosure] at h1
      exact h1.trans (vanishingIdeal_univ_eq_bot n)
    rw [hI]
    have e : (MvPolynomial (Fin n) ℂ ⧸ (⊥ : Ideal (MvPolynomial (Fin n) ℂ))) ≃+*
        MvPolynomial (Fin n) ℂ := RingEquiv.quotientBot _
    rw [ringKrullDim_eq_of_ringEquiv e, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  · intro hdim
    have hge : (Nat.card (Fin n) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) := by
      rw [Nat.card_fin, hdim]
    have hinj := RingHom.injective_of_surjective_of_natCard_le_ringKrullDim_mvPolynomial
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hge
    have hI : I = ⊥ := eq_bot_iff.mpr fun f hf ↦ Ideal.mem_bot.mpr <|
      hinj (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact hf)
    rw [MvPolynomial.zariskiClosure_apply, ← hI_def, hI, MvPolynomial.zeroLocus_bot,
      Set.top_eq_univ]

/-- For a prime ideal $P$ of `MvPolynomial (Fin n ⊕ Fin n) ℂ`, the projection of `zeroLocus ℂ P`
onto the first $n$ coordinates is Zariski dense in $\mathbb{C}^n$ if and only if
`P.comap (inclX n).toRingHom = ⊥`. -/
theorem zariskiClosure_firstProj_zeroLocus_eq_univ_iff_comap_eq_bot {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime] :
    MvPolynomial.zariskiClosure ℂ (firstProj '' MvPolynomial.zeroLocus ℂ P) = Set.univ ↔
      P.comap (inclX n).toRingHom = ⊥ := by
  have hvan : MvPolynomial.vanishingIdeal ℂ (firstProj '' MvPolynomial.zeroLocus ℂ P) =
      P.comap (inclX n).toRingHom := by
    ext f
    simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_image, Ideal.mem_comap,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · intro hf
      have hmem : inclX n f ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ P) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro p hp
        rw [aeval_inclX]
        exact hf (firstProj p) ⟨p, hp, rfl⟩
      rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
        Ideal.IsPrime.radical (inferInstance : P.IsPrime)] at hmem
    · rintro hf _ ⟨p, hp, rfl⟩
      rw [← aeval_inclX]
      exact hp _ hf
  constructor
  · intro hdense
    have h1 := congrArg (MvPolynomial.vanishingIdeal ℂ) hdense
    rw [MvPolynomial.vanishingIdeal_zariskiClosure, hvan] at h1
    exact h1.trans (vanishingIdeal_univ_eq_bot n)
  · intro hbot
    rw [MvPolynomial.zariskiClosure_apply, hvan, hbot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]

end DominantEquiv

/-! ### 3. Rabinowitsch's Trick: Nonempty Intersection Implies Zariski Density -/

section Rabinowitsch

private lemma exists_nonconst_multiple_notMem_prime {n : ℕ} (hn : 1 ≤ n)
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX n).toRingHom = ⊥) {f : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hf : f ∉ P) :
    ∃ g : MvPolynomial (Fin n ⊕ Fin n) ℂ, g ∉ P ∧ f ∣ g ∧
      ∀ c : ℂ, g - MvPolynomial.C c ∉ P := by
  by_cases hfc : ∀ c : ℂ, f - MvPolynomial.C c ∉ P
  · exact ⟨f, hf, dvd_refl f, hfc⟩
  · push Not at hfc
    obtain ⟨c, hfc⟩ := hfc
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [map_zero, sub_zero] at hfc
      exact hf hfc
    let i0 : Fin n := ⟨0, hn⟩
    have hX0 : (MvPolynomial.X (Sum.inl i0) : MvPolynomial (Fin n ⊕ Fin n) ℂ) ∉ P := by
      intro hmem
      have : (MvPolynomial.X i0 : MvPolynomial (Fin n) ℂ) ∈ P.comap (inclX n).toRingHom := by
        simpa [Ideal.mem_comap, inclX_X] using hmem
      rw [hdom, Ideal.mem_bot] at this
      exact MvPolynomial.X_ne_zero i0 this
    refine ⟨MvPolynomial.X (Sum.inl i0) * f, Ideal.IsPrime.mul_notMem inferInstance hX0 hf,
      dvd_mul_left f _, fun d hd ↦ ?_⟩
    have hcomb : MvPolynomial.X (Sum.inl i0) * (f - MvPolynomial.C c) ∈ P :=
      P.mul_mem_left _ hfc
    have hdiff : MvPolynomial.C c * MvPolynomial.X (Sum.inl i0) - MvPolynomial.C d ∈ P := by
      have h1 := P.sub_mem hd hcomb
      have heq : MvPolynomial.X (Sum.inl i0) * f - MvPolynomial.C d -
          MvPolynomial.X (Sum.inl i0) * (f - MvPolynomial.C c) =
          MvPolynomial.C c * MvPolynomial.X (Sum.inl i0) - MvPolynomial.C d := by ring
      rwa [heq] at h1
    have hcomap : MvPolynomial.C c * MvPolynomial.X i0 - MvPolynomial.C d ∈
        P.comap (inclX n).toRingHom := by
      rw [Ideal.mem_comap]
      simpa [inclX_def, map_sub, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X] using hdiff
    rw [hdom, Ideal.mem_bot] at hcomap
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (0 : ℂ))) hcomap
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℂ))) hcomap
    simp only [map_sub, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
      mul_zero, zero_sub, neg_eq_zero, mul_one] at h0 h1
    rw [h0, sub_zero] at h1
    exact hc0 h1

private lemma exists_rabinowitsch_prime_ideal {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX n).toRingHom = ⊥)
    (hnc : ∀ (k : Fin n ⊕ Fin n) (c : ℂ), MvPolynomial.X k - MvPolynomial.C c ∉ P)
    {g : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hgP : g ∉ P)
    (hgnc : ∀ c : ℂ, g - MvPolynomial.C c ∉ P) :
    ∃ Q : Ideal (MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ),
      Q.IsPrime ∧
      Q.comap (inclX (n + 1)).toRingHom = ⊥ ∧
      (∀ (k : Fin (n + 1) ⊕ Fin (n + 1)) (c : ℂ), MvPolynomial.X k - MvPolynomial.C c ∉ Q) ∧
      (∀ p ∈ P, MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc) p ∈ Q) ∧
      MvPolynomial.X (Sum.inr (Fin.last n)) *
        MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc) g - 1 ∈ Q := by
  classical
  let emb : Fin n ⊕ Fin n → Fin (n + 1) ⊕ Fin (n + 1) := Sum.map Fin.castSucc Fin.castSucc
  let ι : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ :=
    MvPolynomial.rename emb
  let R := MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ P
  let : IsDomain R := Ideal.Quotient.isDomain P
  let K := FractionRing R
  let toK : R →+* K := algebraMap R K
  have htoK_inj : Function.Injective toK := IsFractionRing.injective R K
  let gbar : R := Ideal.Quotient.mk P g
  have hgbar0 : gbar ≠ 0 := fun h0 ↦ hgP (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hgK0 : toK gbar ≠ 0 := (map_ne_zero_iff toK htoK_inj).mpr hgbar0
  let valMap : Fin (n + 1) ⊕ Fin (n + 1) → Polynomial K
    | Sum.inl j =>
        Fin.lastCases Polynomial.X
          (fun i ↦ Polynomial.C (toK (Ideal.Quotient.mk P (MvPolynomial.X (Sum.inl i))))) j
    | Sum.inr j =>
        Fin.lastCases (Polynomial.C (toK gbar)⁻¹)
          (fun i ↦ Polynomial.C (toK (Ideal.Quotient.mk P (MvPolynomial.X (Sum.inr i))))) j
  let φ : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ →ₐ[ℂ] Polynomial K :=
    MvPolynomial.aeval valMap
  let Q : Ideal (MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ) := RingHom.ker φ.toRingHom
  let liftR : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] Polynomial K :=
    (Polynomial.CAlgHom (R := ℂ) (A := K)).comp
      ((IsScalarTower.toAlgHom ℂ R K).comp (Ideal.Quotient.mkₐ ℂ P))
  have hφ_ι : ∀ p : MvPolynomial (Fin n ⊕ Fin n) ℂ,
      φ (ι p) = Polynomial.C (toK (Ideal.Quotient.mk P p)) := by
    have hcomp : φ.comp ι = liftR := by
      apply MvPolynomial.algHom_ext
      rintro (i | i) <;> simp [φ, ι, emb, liftR, valMap, toK, Polynomial.CAlgHom] <;> rfl
    intro p; exact DFunLike.congr_fun hcomp p
  refine ⟨Q, RingHom.ker_isPrime φ.toRingHom, ?_, ?_, ?_, ?_⟩
  · rw [eq_bot_iff]; intro p hp; rw [Ideal.mem_bot]
    have hp0 : φ (inclX (n + 1) p) = 0 := hp
    let ePoly := (MvPolynomial.renameEquiv ℂ (finSuccEquivLast (n := n))).trans
      (MvPolynomial.optionEquivLeft ℂ (Fin n))
    let baseAlg : MvPolynomial (Fin n) ℂ →ₐ[ℂ] K :=
      (IsScalarTower.toAlgHom ℂ R K).comp ((Ideal.Quotient.mkₐ ℂ P).comp (inclX n))
    have hbase_inj : Function.Injective baseAlg := by
      intro u v huv
      have hR : Ideal.Quotient.mk P (inclX n u) = Ideal.Quotient.mk P (inclX n v) := htoK_inj huv
      have hsub : u - v ∈ P.comap (inclX n).toRingHom := by
        rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
          ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hR, sub_self]
      rw [hdom, Ideal.mem_bot] at hsub; exact sub_eq_zero.mp hsub
    let evalPoly : Polynomial (MvPolynomial (Fin n) ℂ) →ₐ[ℂ] Polynomial K :=
      Polynomial.mapAlgHom baseAlg
    have hcomp : φ.comp (inclX (n + 1)) = evalPoly.comp ePoly.toAlgHom := by
      apply MvPolynomial.algHom_ext; intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [φ, evalPoly, ePoly, valMap, finSuccEquivLast]
      · intro i
        have hcast : finSuccEquivLast (i.castSucc) = some i := finSuccEquivLast_castSucc i
        simp [φ, evalPoly, ePoly, valMap, baseAlg, toK, hcast, Ideal.Quotient.mkₐ_eq_mk]
    have heval0 : (ePoly p).map baseAlg.toRingHom = 0 := by
      simpa [evalPoly] using (DFunLike.congr_fun hcomp p).symm.trans hp0
    have hePoly0 : ePoly p = 0 :=
      Polynomial.map_injective baseAlg.toRingHom hbase_inj (by rw [heval0, Polynomial.map_zero])
    exact ePoly.injective (by rw [hePoly0, map_zero])
  · intro k c hk
    have h0 : φ (MvPolynomial.X k - MvPolynomial.C c) = 0 := hk
    simp only [map_sub, sub_eq_zero] at h0
    have hφC : φ (MvPolynomial.C c) =
        Polynomial.C (toK (Ideal.Quotient.mk P (MvPolynomial.C c))) := by
      rw [← hφ_ι (MvPolynomial.C c)]; simp [ι]
    rw [hφC] at h0
    rcases k with j | j
    · refine Fin.lastCases (motive := fun j ↦
        φ (MvPolynomial.X (Sum.inl j)) =
          Polynomial.C (toK (Ideal.Quotient.mk P (MvPolynomial.C c))) → False) ?_ ?_ j h0
      · intro h0
        rw [show φ (MvPolynomial.X (Sum.inl (Fin.last n))) = Polynomial.X by simp [φ, valMap]] at h0
        simpa using congrArg Polynomial.natDegree h0
      · intro i h0
        rw [show φ (MvPolynomial.X (Sum.inl i.castSucc)) =
            Polynomial.C (toK (Ideal.Quotient.mk P (MvPolynomial.X (Sum.inl i)))) by
              simp [φ, valMap]] at h0
        have hR := htoK_inj (Polynomial.C_injective h0)
        exact hnc (Sum.inl i) c (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hR, sub_self]))
    · refine Fin.lastCases (motive := fun j ↦
        φ (MvPolynomial.X (Sum.inr j)) =
          Polynomial.C (toK (Ideal.Quotient.mk P (MvPolynomial.C c))) → False) ?_ ?_ j h0
      · intro h0
        rw [show φ (MvPolynomial.X (Sum.inr (Fin.last n))) = Polynomial.C (toK gbar)⁻¹ by
          simp [φ, valMap]] at h0
        have hK := Polynomial.C_injective h0
        have hc0 : c ≠ 0 := by rintro rfl; simp only [map_zero] at hK; exact inv_ne_zero hgK0 hK
        have hmul : toK gbar = toK (Ideal.Quotient.mk P (MvPolynomial.C c⁻¹)) := by
          have h1 : (toK gbar)⁻¹ * toK (Ideal.Quotient.mk P (MvPolynomial.C c⁻¹)) = 1 := by
            rw [hK, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc0, map_one, map_one, map_one]
          simpa [← mul_assoc, mul_inv_cancel₀ hgK0] using (congrArg (toK gbar * ·) h1).symm
        have hR : Ideal.Quotient.mk P g = Ideal.Quotient.mk P (MvPolynomial.C c⁻¹) := htoK_inj hmul
        exact hgnc c⁻¹ (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hR, sub_self]))
      · intro i h0
        rw [show φ (MvPolynomial.X (Sum.inr i.castSucc)) =
            Polynomial.C (toK (Ideal.Quotient.mk P (MvPolynomial.X (Sum.inr i)))) by
              simp [φ, valMap]] at h0
        have hR := htoK_inj (Polynomial.C_injective h0)
        exact hnc (Sum.inr i) c (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hR, sub_self]))
  · intro p hp
    change φ (ι p) = 0
    rw [hφ_ι, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero, map_zero]
  · change φ (MvPolynomial.X (Sum.inr (Fin.last n)) * ι g - 1) = 0
    rw [map_sub, map_mul, map_one, hφ_ι,
      show φ (MvPolynomial.X (Sum.inr (Fin.last n))) = Polynomial.C (toK gbar)⁻¹ by
        simp [φ, valMap], ← Polynomial.C_mul, inv_mul_cancel₀ hgK0, map_one, sub_self]

/-- **Rabinowitsch's trick** for the graph of $\Gamma$: if every irreducible affine variety
$V = \mathrm{zeroLocus}\;\mathbb{C}\;Q \subseteq \mathbb{C}^{2m}$ ($m \ge 1$) with dominant first
projection and no constant coordinates meets `gammaGraphSet m` at some point, then for every such
variety $V \subseteq \mathbb{C}^{2n}$, `V ∩ gammaGraphSet n` is Zariski dense in $V$. -/
theorem zariskiDense_inter_gammaGraph_of_forall_nonempty
    (hnonempty : ∀ (m : ℕ), 1 ≤ m →
      ∀ (Q : Ideal (MvPolynomial (Fin m ⊕ Fin m) ℂ)), Q.IsPrime →
        Q.comap (inclX m).toRingHom = ⊥ →
        (∀ (k : Fin m ⊕ Fin m) (c : ℂ),
          MvPolynomial.X k - MvPolynomial.C c ∉ Q) →
        (MvPolynomial.zeroLocus ℂ Q ∩ gammaGraphSet m).Nonempty)
    {n : ℕ} (hn : 1 ≤ n)
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX n).toRingHom = ⊥)
    (hnc : ∀ (k : Fin n ⊕ Fin n) (c : ℂ), MvPolynomial.X k - MvPolynomial.C c ∉ P) :
    MvPolynomial.zariskiClosure ℂ (MvPolynomial.zeroLocus ℂ P ∩ gammaGraphSet n) =
      MvPolynomial.zeroLocus ℂ P := by
  classical
  refine subset_antisymm
    ((MvPolynomial.zariskiClosure_isClosed_zeroLocus P).closure_le_iff.mpr Set.inter_subset_left) ?_
  intro x hx
  rw [MvPolynomial.mem_zariskiClosure_iff]
  intro f hf
  by_contra hfx
  have hfP : f ∉ P := fun hmem ↦ hfx (hx f hmem)
  obtain ⟨g, hgP, ⟨q, hq⟩, hgnc⟩ := exists_nonconst_multiple_notMem_prime hn hdom hfP
  obtain ⟨Q, hQprime, hQdom, hQnc, hPQ, hrel⟩ :=
    exists_rabinowitsch_prime_ideal hdom hnc hgP hgnc
  obtain ⟨y, hyQ, hyG⟩ := hnonempty (n + 1) (by omega) Q hQprime hQdom hQnc
  let emb : Fin n ⊕ Fin n → Fin (n + 1) ⊕ Fin (n + 1) := Sum.map Fin.castSucc Fin.castSucc
  let y' : Fin n ⊕ Fin n → ℂ := y ∘ emb
  have hy'P : y' ∈ MvPolynomial.zeroLocus ℂ P := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    simpa [y', emb, MvPolynomial.aeval_rename] using hyQ _ (hPQ p hp)
  have hy'G : y' ∈ gammaGraphSet n :=
    ⟨fun i m ↦ by simpa [y', emb] using hyG.1 i.castSucc m,
      fun i ↦ by simpa [y', emb] using hyG.2 i.castSucc⟩
  have hfy' : MvPolynomial.aeval y' f = 0 := hf y' ⟨hy'P, hy'G⟩
  have hgy' : MvPolynomial.aeval y' g = 0 := by rw [hq, map_mul, hfy', zero_mul]
  have hrel_eval := hyQ _ hrel
  simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X,
    MvPolynomial.aeval_rename] at hrel_eval
  have hgy'_eq : MvPolynomial.aeval (y ∘ emb) g = 0 := hgy'
  rw [hgy'_eq, mul_zero, zero_sub, neg_eq_zero] at hrel_eval
  exact one_ne_zero hrel_eval

end Rabinowitsch

end Papers.arxiv_2310_01658
