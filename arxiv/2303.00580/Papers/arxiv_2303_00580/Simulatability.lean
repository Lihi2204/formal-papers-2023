module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Zaccaria, "The propagation game:
   on simulatability, correlation matrices, and probing security", arXiv:2303.00580,
   https://arxiv.org/abs/2303.00580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00580.StringDiagrams
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.TFAE
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Simulatability as a Propagation Game

This module formalizes Section 3.3 (`main.tex:419-468`) of Vittorio Zaccaria,
*The propagation game: on simulatability, correlation matrices, and probing security*
(`arXiv:2303.00580`).

## Main definitions

* `Papers.arxiv_2303_00580.subBitProj`, `subBitPad`: order-preserving wire projection and
  zero-padding on a chosen wire subset `I : Finset (Fin n)`.
* `Papers.arxiv_2303_00580.eraseMask`: the `FinProbVectR` wire-erasure morphism $W_{\kappa_I}$
  retaining wires in `I` and erasing all wires outside `I` (`main.tex:433-438`).
* `Papers.arxiv_2303_00580.randomInject`: the `FinProbVectR` morphism $W_{\rho_r}$ appending
  `r` uniform random bits (`main.tex:435`).
* `Papers.arxiv_2303_00580.SimulatableOn`, `SimulatableWith`, `CircuitSimulatable`:
  algebraic refactoring simulatability $M = W_{S_r} W_{\kappa_I}$ and $d$-simulatability
  (`main.tex:430-438`).
* `Papers.arxiv_2303_00580.DistSimulatableOn`, `NonInterferingOn`, `SpectralZeroOutside`:
  distributional, Markov-kernel non-interference, and Fourier/spectral characterizations.
* `Papers.arxiv_2303_00580.refreshM2Fun`, `refreshM2`: the 3-share `refreshM2` gadget
  (`main.tex:459-468`, `fig:refresh`).

## Main results

* `simulatableOn_tfae`: four-way equivalence between algebraic refactorization (`SimulatableOn`),
  distributional equivalence (`DistSimulatableOn`), kernel non-interference (`NonInterferingOn`),
  and vanishing correlation-matrix columns outside `I` (`SpectralZeroOutside`).
* `simulatableOn_of_rDiagramEq`: soundness of syntactic erase-propagation derivations in
  `RDiagramEq` (`main.tex:426-438`).
* `simulatableOn_comp_factor`: compositional erase-propagation lemma used for PINI composition.
* `cut_rule_zero_simulatable`, `and_random_not_zero_simulatable`: Example 1 (`main.tex:449-457`)
  and contrast with the `AND` gate.
* `refreshM2_correct`, `refreshM2_probe_c22_zero_simulatable`,
  `refreshM2_outputs_not_two_simulatable`: Example 2 (`main.tex:459-468`) showing every wire
  paired with `c_{2,2}` is `0`-simulatable while the full 3-share output is not `2`-simulatable.
-/

public section

namespace Papers.arxiv_2303_00580

open CategoryTheory CategoryTheory.MonoidalCategory Cslib Cslib.BitString
  Cslib.Probability.PMF Finset Matrix
open scoped BigOperators

/-! ### Wire-Subset Projection, Padding, and Erase Masks -/

/-- Project an `n`-bit vector onto the ordered coordinates in `I : Finset (Fin n)`. -/
def subBitProj {n : ℕ} (I : Finset (Fin n)) (x : BitString n) : BitString I.card :=
  fun k ↦ x (I.orderEmbOfFin rfl k)

theorem subBitProj_apply {n : ℕ} (I : Finset (Fin n)) (x : BitString n) (k : Fin I.card) :
    subBitProj I x k = x (I.orderEmbOfFin rfl k) := by
  rfl

theorem subBitProj_eq_iff {n : ℕ} (I : Finset (Fin n)) (x x' : BitString n) :
    subBitProj I x = subBitProj I x' ↔ ∀ i ∈ I, x i = x' i := by
  constructor
  · intro h i hi
    have hmem : i ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    rcases hmem with ⟨k, rfl⟩
    exact congrFun h k
  · intro h
    funext k
    exact h _ (Finset.orderEmbOfFin_mem I rfl k)

/-- Pad a bit-vector on `I.card` wires to `n` wires by filling coordinates outside `I` with
`false`. -/
def subBitPad {n : ℕ} (I : Finset (Fin n)) (y : BitString I.card) : BitString n :=
  fun i ↦ if h : i ∈ I then y ((I.orderIsoOfFin rfl).symm ⟨i, h⟩) else false

theorem subBitPad_apply {n : ℕ} (I : Finset (Fin n)) (y : BitString I.card) (i : Fin n) :
    subBitPad I y i = if h : i ∈ I then y ((I.orderIsoOfFin rfl).symm ⟨i, h⟩) else false := by
  rfl

theorem subBitPad_of_not_mem {n : ℕ} (I : Finset (Fin n)) (y : BitString I.card)
    {i : Fin n} (hi : i ∉ I) :
    subBitPad I y i = false := by
  simp [subBitPad, hi]

theorem subBitProj_subBitPad {n : ℕ} (I : Finset (Fin n)) (y : BitString I.card) :
    subBitProj I (subBitPad I y) = y := by
  funext k
  have hmem : I.orderEmbOfFin rfl k ∈ I := Finset.orderEmbOfFin_mem I rfl k
  simp only [subBitProj_apply, subBitPad_apply, hmem, ↓reduceDIte]
  have hsub : (⟨I.orderEmbOfFin rfl k, hmem⟩ : I) = I.orderIsoOfFin rfl k := by
    ext
    simp [Finset.coe_orderIsoOfFin_apply]
  rw [hsub, OrderIso.symm_apply_apply]

theorem subBitPad_subBitProj_mem {n : ℕ} (I : Finset (Fin n)) (x : BitString n)
    {i : Fin n} (hi : i ∈ I) :
    subBitPad I (subBitProj I x) i = x i := by
  simp only [subBitPad_apply, hi, ↓reduceDIte, subBitProj_apply]
  have heq : I.orderEmbOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
    have h1 := (Finset.coe_orderIsoOfFin_apply I rfl ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)).symm
    rw [OrderIso.apply_symm_apply] at h1
    exact h1
  rw [heq]

theorem dotProduct_subBitProj {n : ℕ} (I : Finset (Fin n)) (ω : BitString I.card)
    (x : BitString n) :
    ω ⬝ᵥ subBitProj I x = subBitPad I ω ⬝ᵥ x := by
  simp only [dotProduct, subBitProj_apply]
  have h1 :
      ∑ k : Fin I.card, ω k * x (I.orderEmbOfFin rfl k) =
        ∑ i ∈ I, subBitPad I ω i * x i := by
    rw [← Finset.sum_coe_sort I (fun i ↦ subBitPad I ω i * x i)]
    refine Fintype.sum_equiv (I.orderIsoOfFin rfl).toEquiv _ _ fun k ↦ ?_
    have hmem : I.orderEmbOfFin rfl k ∈ I := Finset.orderEmbOfFin_mem I rfl k
    have hcoe : (I.orderIsoOfFin rfl k : Fin n) = I.orderEmbOfFin rfl k :=
      Finset.coe_orderIsoOfFin_apply I rfl k
    simp only [RelIso.coe_fn_toEquiv, subBitPad_apply, hcoe, hmem, ↓reduceDIte]
    have hsub : (⟨I.orderEmbOfFin rfl k, hmem⟩ : I) = I.orderIsoOfFin rfl k :=
      Subtype.ext hcoe.symm
    rw [hsub, OrderIso.symm_apply_apply]
  rw [h1]
  refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
  simp [subBitPad_of_not_mem I ω hi, Bool.mul_eq_and, Bool.zero_eq_false]

theorem parityChar_subBitProj {n : ℕ} (I : Finset (Fin n)) (ω : BitString I.card)
    (x : BitString n) :
    parityChar ω (subBitProj I x) = parityChar (subBitPad I ω) x := by
  rw [parityChar_eq_ite, parityChar_eq_ite, dotProduct_subBitProj]

/-- Erase-mask morphism $W_{\kappa_I} : \langle n \rangle \to \langle \lvert I \rvert \rangle$ in
`FinProbVectR` retaining the wires in `I` and erasing all wires outside `I`
(`main.tex:433-438`). -/
noncomputable def eraseMask {n : ℕ} (I : Finset (Fin n)) :
    (⟨n⟩ : FinProbVectR) ⟶ ⟨I.card⟩ :=
  FinProbVectR.ofFun (subBitProj I)

theorem eraseMask_toKernel {n : ℕ} (I : Finset (Fin n)) (x : BitString n) :
    (eraseMask I).toKernel x = PMF.pure (subBitProj I x) := by
  exact congrFun (FinProbVectR.ofFun_toKernel (subBitProj I)) x

/-- Exact correlation-matrix entries of an erase mask: $(W_{\kappa_I})_{\omega, \alpha} = 1$
iff $\alpha$ is the zero-padded lift of $\omega$ to `Fin n` (supported inside `I`). -/
theorem eraseMask_mat {n : ℕ} (I : Finset (Fin n)) (ω : BitString I.card) (α : BitString n) :
    (eraseMask I).mat ω α = if α = subBitPad I ω then 1 else 0 := by
  rw [eraseMask, FinProbVectR.ofFun_mat, corrMatrix_apply]
  simp_rw [parityChar_subBitProj, ← parityChar_add_left]
  rw [sum_parityChar]
  have hiff : subBitPad I ω + α = 0 ↔ α = subBitPad I ω := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor, Bool.zero_eq_false]
    constructor <;> intro h i <;> have hi := h i <;>
      cases h1 : subBitPad I ω i <;> cases h2 : α i <;> simp_all
  simp only [hiff]
  split_ifs
  · rw [← mul_pow]; norm_num
  · simp

/-- Erasing the unique wire of `⟨1⟩` coincides with `FinProbVectR.ofDet eraseGate`. -/
theorem eraseMask_empty_one :
    eraseMask (∅ : Finset (Fin 1)) = FinProbVectR.ofDet eraseGate := by
  apply FinProbVectR.hom_ext_toKernel
  funext x
  change (eraseMask (∅ : Finset (Fin 1))).toKernel x = (FinProbVectR.ofDet eraseGate).toKernel x
  rw [eraseMask_toKernel, FinProbVectR.ofDet_toKernel]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Randomness-injection morphism $W_{\rho_r} : \langle n \rangle \to \langle n + r \rangle$
appending `r` uniform random bits (`main.tex:435`). -/
noncomputable def randomInject (n r : ℕ) : (⟨n⟩ : FinProbVectR) ⟶ ⟨n + r⟩ :=
  (ρ_ (⟨n⟩ : FinProbVectR)).inv ≫ (𝟙 (⟨n⟩ : FinProbVectR) ⊗ₘ (RDiagram.randomN r).eval)

theorem randomInject_toKernel (n r : ℕ) (x : BitString n) :
    (randomInject n r).toKernel x =
      (uniformOfFintype (BitString r)).map fun ρ ↦ bitAppend x ρ := by
  simp only [randomInject, FinProbVectR.comp_toKernel, FinProbVectR.rightUnitor_inv_toKernel,
    FinProbVectR.tensorHom_eq_toKernel, FinProbVectR.id_toKernel, PMF.pure_bind,
    kernelTensor_apply, RDiagram.randomN_eval_toKernel, indepProdPMF_eq_bind]
  have hL : bitLeft (bitCast (Nat.add_zero n).symm x) = x := by
    funext i; simp [bitLeft_apply]
  rw [hL]

/-- Composing `randomInject n r` with a deterministic circuit `ofFun f` yields `ofCircuit r f`. -/
theorem randomInject_comp_ofFun {n r m : ℕ} (f : BitString (n + r) → BitString m) :
    randomInject n r ≫ FinProbVectR.ofFun f = FinProbVectR.ofCircuit r f := by
  apply FinProbVectR.hom_ext_toKernel
  funext x
  rw [FinProbVectR.comp_toKernel]
  dsimp only
  rw [randomInject_toKernel, FinProbVectR.ofFun_toKernel,
    FinProbVectR.ofCircuit_toKernel, randomizedKernel_apply]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-! ### Four Equivalent Definitions of Simulatability (§3.3) -/

/-- **Algebraic simulatability on wire set `I`** (`main.tex:433-438`):
`M` factors through the erase mask $W_{\kappa_I}$ as $M = W_{S} W_{\kappa_I}$ in `FinProbVectR`. -/
def SimulatableOn {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩) (I : Finset (Fin n)) : Prop :=
  ∃ S : (⟨I.card⟩ : FinProbVectR) ⟶ ⟨o⟩, M = eraseMask I ≫ S

/-- **$d$-simulatability** (`main.tex:430-438`):
`M` is simulatable using a wire set `I` of cardinality at most `d`. -/
def SimulatableWith {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩) (d : ℕ) : Prop :=
  ∃ I : Finset (Fin n), I.card ≤ d ∧ SimulatableOn M I

/-- **Circuit $d$-simulatability** (`main.tex:433-438`):
a circuit `C` with `n` input wires, `r` random wires, and `m` output/probe wires is
`d`-simulatable on output subset `O` iff $W_{\sigma_O} W_C W_{\rho_r}$ is `d`-simulatable. -/
def CircuitSimulatable {n r m : ℕ} (C : (⟨n + r⟩ : FinProbVectR) ⟶ ⟨m⟩)
    (O : Finset (Fin m)) (d : ℕ) : Prop :=
  SimulatableWith (randomInject n r ≫ C ≫ eraseMask O) d

/-- **Distributional simulatability on `I`** (`main.tex:420-424`):
there is a simulator `S` whose output distribution on the restricted input `p.map (subBitProj I)`
matches `p.bind M.toKernel` for every input distribution `p`. -/
def DistSimulatableOn {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩) (I : Finset (Fin n)) : Prop :=
  ∃ S : (⟨I.card⟩ : FinProbVectR) ⟶ ⟨o⟩,
    ∀ p : PMF (BitString n), p.bind M.toKernel = (p.map (subBitProj I)).bind S.toKernel

/-- **Non-interference on `I`**: the Markov kernel of `M` depends only on the input coordinates
in `I`. -/
def NonInterferingOn {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩) (I : Finset (Fin n)) : Prop :=
  ∀ x x' : BitString n, (∀ i ∈ I, x i = x' i) → M.toKernel x = M.toKernel x'

/-- **Spectral characterization of simulatability on `I`**: every column of the correlation matrix
`M.mat` indexed by a mask $\alpha$ supported outside `I` is identically zero. -/
def SpectralZeroOutside {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩) (I : Finset (Fin n)) : Prop :=
  ∀ (ω : BitString o) (α : BitString n), (∃ i, i ∉ I ∧ α i = true) → M.mat ω α = 0

/-- **Four-way characterization of simulatability** (`main.tex:419-448`):
algebraic refactoring in `FinProbVectR`, distributional equivalence, kernel non-interference,
and vanishing correlation-matrix columns outside `I` are all equivalent. -/
theorem simulatableOn_tfae {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩) (I : Finset (Fin n)) :
    List.TFAE [
      SimulatableOn M I,
      DistSimulatableOn M I,
      NonInterferingOn M I,
      SpectralZeroOutside M I
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨S, rfl⟩
    refine ⟨S, fun p ↦ ?_⟩
    rw [FinProbVectR.comp_toKernel]
    simp only [eraseMask_toKernel, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  tfae_have 2 → 3 := by
    rintro ⟨S, hS⟩ x x' hagree
    have hx := hS (PMF.pure x)
    have hx' := hS (PMF.pure x')
    simp only [PMF.pure_bind] at hx hx'
    rw [hx, hx']
    have hproj : subBitProj I x = subBitProj I x' := (subBitProj_eq_iff I x x').mpr hagree
    simp only [PMF.map, PMF.pure_bind, Function.comp_def, hproj]
  tfae_have 3 → 1 := by
    intro hni
    refine ⟨FinProbVectR.ofFun (subBitPad I) ≫ M, ?_⟩
    apply FinProbVectR.hom_ext_toKernel
    funext x
    rw [FinProbVectR.comp_toKernel]
    dsimp only
    rw [eraseMask_toKernel, PMF.pure_bind, FinProbVectR.comp_toKernel]
    dsimp only
    rw [FinProbVectR.ofFun_toKernel, PMF.pure_bind]
    exact hni x (subBitPad I (subBitProj I x)) fun i hi ↦ (subBitPad_subBitProj_mem I x hi).symm
  tfae_have 1 → 4 := by
    rintro ⟨S, rfl⟩ ω α ⟨i, hi, hαi⟩
    rw [FinProbVectR.comp_mat, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [eraseMask_mat]
    have hne : α ≠ subBitPad I β := by
      intro heq
      have h1 := congrFun heq i
      rw [hαi, subBitPad_of_not_mem I β hi] at h1
      exact Bool.noConfusion h1
    simp [hne]
  tfae_have 4 → 3 := by
    intro hspec x x' hagree
    apply pmfToReal_injective
    apply walshFourier_injective
    have hW : ∀ u : BitString n,
        walshFourier (pmfToReal (M.toKernel u)) =
          M.mat *ᵥ walshFourier (pmfToReal (PMF.pure u)) := by
      intro u
      have h1 := kernelCorrMatrix_mulVec_walshFourier M.toKernel (PMF.pure u)
      rw [PMF.pure_bind, ← M.mat_eq_kernelCorrMatrix] at h1
      exact h1.symm
    rw [hW x, hW x']
    funext ω
    simp only [Matrix.mulVec, dotProduct, walshFourier_pure]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hsupp : ∃ i, i ∉ I ∧ α i = true
    · rw [hspec ω α hsupp, zero_mul, zero_mul]
    · congr 1
      rw [parityChar_eq_ite, parityChar_eq_ite]
      have hdot : α ⬝ᵥ x = α ⬝ᵥ x' := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ I
        · rw [hagree i hi]
        · have hαf : α i = false := by
            cases h : α i
            · rfl
            · exfalso; exact hsupp ⟨i, hi, h⟩
          simp [hαf, Bool.mul_eq_and]
      rw [hdot]
  tfae_finish

theorem simulatableOn_iff_distSimulatableOn {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩)
    (I : Finset (Fin n)) :
    SimulatableOn M I ↔ DistSimulatableOn M I :=
  (simulatableOn_tfae M I).out 1 2

theorem simulatableOn_iff_nonInterferingOn {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩)
    (I : Finset (Fin n)) :
    SimulatableOn M I ↔ NonInterferingOn M I :=
  (simulatableOn_tfae M I).out 1 3

theorem simulatableOn_iff_kernel_eq {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩)
    (I : Finset (Fin n)) :
    SimulatableOn M I ↔
      ∀ x x' : BitString n, (∀ i ∈ I, x i = x' i) → M.toKernel x = M.toKernel x' :=
  simulatableOn_iff_nonInterferingOn M I

theorem simulatableOn_iff_spectralZeroOutside {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩)
    (I : Finset (Fin n)) :
    SimulatableOn M I ↔ SpectralZeroOutside M I :=
  (simulatableOn_tfae M I).out 1 4

/-! ### Propagation-Game Structural Lemmas & Soundness -/

/-- Monotonicity of simulatability in the permitted input wire set `I`. -/
theorem simulatableOn_mono {n o : ℕ} {M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩}
    {I J : Finset (Fin n)} (hIJ : I ⊆ J) (h : SimulatableOn M I) :
    SimulatableOn M J := by
  rw [simulatableOn_iff_nonInterferingOn] at h ⊢
  intro x x' hagree
  exact h x x' fun i hi ↦ hagree i (hIJ hi)

/-- Post-composition preserves simulatability on `I`. -/
theorem simulatableOn_comp_right {n m o : ℕ} {M : (⟨n⟩ : FinProbVectR) ⟶ ⟨m⟩}
    (N : (⟨m⟩ : FinProbVectR) ⟶ ⟨o⟩) {I : Finset (Fin n)} (h : SimulatableOn M I) :
    SimulatableOn (M ≫ N) I := by
  rcases h with ⟨S, rfl⟩
  exact ⟨S ≫ N, Category.assoc _ _ _⟩

/-- **Compositional erase propagation**: if `M₂` is simulatable on intermediate wire set `J`
and `M₁ ≫ eraseMask J` is simulatable on input wire set `I`, then `M₁ ≫ M₂` is simulatable
on `I`. -/
theorem simulatableOn_comp_factor {n m o : ℕ}
    {M₁ : (⟨n⟩ : FinProbVectR) ⟶ ⟨m⟩} {M₂ : (⟨m⟩ : FinProbVectR) ⟶ ⟨o⟩}
    {I : Finset (Fin n)} {J : Finset (Fin m)}
    (h₂ : SimulatableOn M₂ J) (h₁ : SimulatableOn (M₁ ≫ eraseMask J) I) :
    SimulatableOn (M₁ ≫ M₂) I := by
  rcases h₂ with ⟨S₂, hS₂⟩
  rcases h₁ with ⟨S₁, hS₁⟩
  refine ⟨S₁ ≫ S₂, ?_⟩
  rw [hS₂, ← Category.assoc, hS₁, Category.assoc]

/-- **Soundness of the syntactic propagation game** (`main.tex:426-438`):
if an `RDiagram` `d` can be rewritten via `RDiagramEq` into `κ ≫ s` where `κ.eval = eraseMask I`,
then `d.eval` is simulatable on `I`. -/
theorem simulatableOn_of_rDiagramEq {n o : ℕ} {I : Finset (Fin n)}
    {d : RDiagram n o} {κ : RDiagram n I.card} {s : RDiagram I.card o}
    (heq : RDiagramEq d (κ.comp s)) (hκ : κ.eval = eraseMask I) :
    SimulatableOn d.eval I := by
  refine ⟨s.eval, ?_⟩
  have hsound := rDiagramEq_sound heq
  rw [RDiagram.eval_comp, hκ] at hsound
  exact hsound

/-- A morphism is `0`-simulatable iff its Markov kernel is independent of all inputs. -/
theorem simulatableWith_zero_iff_const {n o : ℕ} (M : (⟨n⟩ : FinProbVectR) ⟶ ⟨o⟩) :
    SimulatableWith M 0 ↔ ∀ x x' : BitString n, M.toKernel x = M.toKernel x' := by
  constructor
  · rintro ⟨I, hI, hsim⟩ x x'
    have hIempty : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hI)
    subst hIempty
    rw [simulatableOn_iff_nonInterferingOn] at hsim
    exact hsim x x' fun i hi ↦ absurd hi (Finset.notMem_empty i)
  · intro hconst
    refine ⟨∅, by simp, ?_⟩
    rw [simulatableOn_iff_nonInterferingOn]
    intro x x' _
    exact hconst x x'

/-! ### Example 1: Cut Rule as Minimal 0-Simulatability (`main.tex:449-457`) -/

/-- **Example 1 (`main.tex:449-457`)**: masking one wire with a uniform random bit via `XOR`
is `0`-simulatable (`W_⊕ (|0⟩ ⊗ I) = |0⟩ ∘ W_!`, so `d = 0` inputs suffice). -/
theorem cut_rule_zero_simulatable :
    SimulatableWith
      ((λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
        FinProbVectR.ofDet xorGate)
      0 := by
  refine ⟨∅, by simp, randomGate, ?_⟩
  rw [eraseMask_empty_one]
  exact cut_rule_left

/-- Syntactic propagation-game witness for Example 1 (`main.tex:453`). -/
theorem cut_rule_rDiagram_zero_simulatable :
    SimulatableOn
      (((RDiagram.cast (Nat.zero_add 1).symm).comp
        ((RDiagram.random.tensor (RDiagram.id 1)).comp RDiagram.xor)).eval)
      (∅ : Finset (Fin 1)) := by
  refine simulatableOn_of_rDiagramEq RDiagramEq.cut_left ?_
  rw [eraseMask_empty_one]
  exact RDiagram.eval_erase

/-- Contrast with Example 1 (`main.tex:406-417`): masking via `AND` is NOT `0`-simulatable. -/
theorem and_random_not_zero_simulatable :
    ¬ SimulatableWith
      ((λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
        FinProbVectR.ofDet andGate)
      0 := by
  rintro ⟨I, hI, hsim⟩
  have hIempty : I = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hI)
  subst hIempty
  rw [simulatableOn_iff_spectralZeroOutside] at hsim
  have hzero := hsim (fun _ ↦ true) (fun _ ↦ true) ⟨0, Finset.notMem_empty 0, rfl⟩
  rw [and_random_mat] at hzero
  norm_num at hzero

/-! ### Example 2: The 3-Share `refreshM2` Gadget (`main.tex:459-468`, `fig:refresh`) -/

/-- Combinational circuit of the 3-share quadratic/circular refresh gadget `refreshM2`
(`main.tex:459-468`, Barthe et al. 2016):
- Inputs `z 0, z 1, z 2` are the three input shares `a₀, a₁, a₂`.
- Inputs `z 3, z 4, z 5` are three fresh uniform random bits `r₀, r₁, r₂`.
- Outputs are the 9 observable wires `(c₀₂, c₁₂, c₂₂, c₀₁, c₁₁, c₂₁, r₀, r₁, r₂)` where:
  - `c₀₁ = a₀ ⊕ r₀`, `c₁₁ = a₁ ⊕ r₀`, `c₂₁ = a₂ ⊕ r₁`,
  - `c₀₂ = c₀₁ ⊕ r₁`, `c₁₂ = c₁₁ ⊕ r₂`, `c₂₂ = c₂₁ ⊕ r₂`. -/
def refreshM2Fun (z : BitString (3 + 3)) : BitString 9 :=
  fun i ↦
    let a0 := z 0; let a1 := z 1; let a2 := z 2
    let r0 := z 3; let r1 := z 4; let r2 := z 5
    match i with
    | ⟨0, _⟩ => (a0 ^^ r0) ^^ r1
    | ⟨1, _⟩ => (a1 ^^ r0) ^^ r2
    | ⟨2, _⟩ => (a2 ^^ r1) ^^ r2
    | ⟨3, _⟩ => a0 ^^ r0
    | ⟨4, _⟩ => a1 ^^ r0
    | ⟨5, _⟩ => a2 ^^ r1
    | ⟨6, _⟩ => r0
    | ⟨7, _⟩ => r1
    | ⟨8, _⟩ => r2

/-- The `refreshM2` gadget as a `FinProbVectR` morphism from 3 input shares to its 9
observable wires (3 outputs `c₀₂, c₁₂, c₂₂` followed by 6 internal wires). -/
noncomputable def refreshM2 : (⟨3⟩ : FinProbVectR) ⟶ ⟨9⟩ :=
  FinProbVectR.ofCircuit 3 refreshM2Fun

/-- Correctness of `refreshM2`: the XOR of the three output shares `(c₀₂, c₁₂, c₂₂)` equals the
XOR of the three input shares `(a₀, a₁, a₂)` for every randomness choice. -/
theorem refreshM2_correct (z : BitString (3 + 3)) :
    (refreshM2Fun z 0 ^^ refreshM2Fun z 1 ^^ refreshM2Fun z 2) = (z 0 ^^ z 1 ^^ z 2) := by
  simp only [refreshM2Fun]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> cases z 4 <;> cases z 5 <;> rfl

/-- **Example 2 (`main.tex:459-468`, `fig:refresh`)**: in `refreshM2`, for EVERY wire
`p ≠ 2` (every internal probe `c₀₁, c₁₁, c₂₁, r₀, r₁, r₂` as well as `c₀₂, c₁₂`),
the pair `(p, c₂₂)` is **`0`-simulatable** (depends on zero input shares). -/
theorem refreshM2_probe_c22_zero_simulatable (p : Fin 9) (hp : p ≠ 2) :
    SimulatableWith (refreshM2 ≫ eraseMask ({p, 2} : Finset (Fin 9))) 0 := by
  rw [simulatableWith_zero_iff_const]
  intro x x'
  simp only [FinProbVectR.comp_toKernel, refreshM2, FinProbVectR.ofCircuit_toKernel,
    randomizedKernel_apply, eraseMask_toKernel, PMF.bind_map, Function.comp_def]
  change (uniformOfFintype (BitString 3)).map
      (fun r ↦ subBitProj ({p, 2} : Finset (Fin 9)) (refreshM2Fun (bitAppend x r))) =
    (uniformOfFintype (BitString 3)).map
      (fun r ↦ subBitProj ({p, 2} : Finset (Fin 9)) (refreshM2Fun (bitAppend x' r)))
  let d0 : Bool := x 0 ^^ x' 0
  let d1 : Bool := x 1 ^^ x' 1
  let d2 : Bool := x 2 ^^ x' 2
  let δ : BitString 3 :=
    match p with
    | ⟨0, _⟩ => fun j ↦ match j with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => false | ⟨2, _⟩ => d2
    | ⟨1, _⟩ => fun j ↦ match j with | ⟨0, _⟩ => d1 | ⟨1, _⟩ => d2 | ⟨2, _⟩ => false
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => fun j ↦ match j with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => false | ⟨2, _⟩ => d2
    | ⟨4, _⟩ => fun j ↦ match j with | ⟨0, _⟩ => d1 | ⟨1, _⟩ => false | ⟨2, _⟩ => d2
    | ⟨5, _⟩ => fun j ↦ match j with | ⟨0, _⟩ => false | ⟨1, _⟩ => d2 | ⟨2, _⟩ => false
    | ⟨6, _⟩ => fun j ↦ match j with | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => d2
    | ⟨7, _⟩ => fun j ↦ match j with | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => d2
    | ⟨8, _⟩ => fun j ↦ match j with | ⟨0, _⟩ => false | ⟨1, _⟩ => d2 | ⟨2, _⟩ => false
  have hshift :
      (uniformOfFintype (BitString 3)).map (Equiv.addRight δ) =
        uniformOfFintype (BitString 3) :=
    uniformOfFintype_map_equiv (Equiv.addRight δ)
  conv_rhs => rw [← hshift, PMF.map_comp]
  congr 1
  funext r
  rw [Function.comp_def, Equiv.coe_addRight, subBitProj_eq_iff]
  intro w hw
  have hw' : w = p ∨ w = 2 := by simpa using hw
  have hbit : ∀ (u : BitString 3) (ρ : BitString 3),
      bitAppend u ρ 0 = u 0 ∧ bitAppend u ρ 1 = u 1 ∧ bitAppend u ρ 2 = u 2 ∧
      bitAppend u ρ 3 = ρ 0 ∧ bitAppend u ρ 4 = ρ 1 ∧ bitAppend u ρ 5 = ρ 2 := by
    intro u ρ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [bitAppend_apply]
  rcases hbit x r with ⟨hx0, hx1, hx2, hr0, hr1, hr2⟩
  rcases hbit x' (r + δ) with ⟨hx'0, hx'1, hx'2, hr'0, hr'1, hr'2⟩
  have hadd : ∀ j : Fin 3, (r + δ) j = (r j ^^ δ j) := fun _ ↦ Bool.add_eq_xor _ _
  rcases hw' with hwp | hw2
  · rw [hwp]
    fin_cases p
    · -- p = 0 (c02)
      simp only [refreshM2Fun, hx0, hr0, hr1, hx'0, hr'0, hr'1, hadd, δ, d0, d2]
      cases x 0 <;> cases x' 0 <;> cases r 0 <;> cases r 1 <;> rfl
    · -- p = 1 (c12)
      simp only [refreshM2Fun, hx1, hr0, hr2, hx'1, hr'0, hr'2, hadd, δ, d1, d2]
      cases x 1 <;> cases x' 1 <;> cases r 0 <;> cases r 2 <;> rfl
    · exact absurd rfl hp
    · -- p = 3 (c01)
      simp only [refreshM2Fun, hx0, hr0, hx'0, hr'0, hadd, δ, d0]
      cases x 0 <;> cases x' 0 <;> cases r 0 <;> rfl
    · -- p = 4 (c11)
      simp only [refreshM2Fun, hx1, hr0, hx'1, hr'0, hadd, δ, d1]
      cases x 1 <;> cases x' 1 <;> cases r 0 <;> rfl
    · -- p = 5 (c21)
      simp only [refreshM2Fun, hx2, hr1, hx'2, hr'1, hadd, δ, d2]
      cases x 2 <;> cases x' 2 <;> cases r 1 <;> rfl
    · -- p = 6 (r0)
      simp only [refreshM2Fun, hr0, hr'0, hadd, δ]
      cases r 0 <;> rfl
    · -- p = 7 (r1)
      simp only [refreshM2Fun, hr1, hr'1, hadd, δ]
      cases r 1 <;> rfl
    · -- p = 8 (r2)
      simp only [refreshM2Fun, hr2, hr'2, hadd, δ]
      cases r 2 <;> rfl
  · -- w = 2 (c22)
    rw [hw2]
    fin_cases p
    · simp only [refreshM2Fun, hx2, hr1, hr2, hx'2, hr'1, hr'2, hadd, δ, d2]
      cases x 2 <;> cases x' 2 <;> cases r 1 <;> cases r 2 <;> rfl
    · simp only [refreshM2Fun, hx2, hr1, hr2, hx'2, hr'1, hr'2, hadd, δ, d2]
      cases x 2 <;> cases x' 2 <;> cases r 1 <;> cases r 2 <;> rfl
    · exact absurd rfl hp
    · simp only [refreshM2Fun, hx2, hr1, hr2, hx'2, hr'1, hr'2, hadd, δ, d2]
      cases x 2 <;> cases x' 2 <;> cases r 1 <;> cases r 2 <;> rfl
    · simp only [refreshM2Fun, hx2, hr1, hr2, hx'2, hr'1, hr'2, hadd, δ, d2]
      cases x 2 <;> cases x' 2 <;> cases r 1 <;> cases r 2 <;> rfl
    · simp only [refreshM2Fun, hx2, hr1, hr2, hx'2, hr'1, hr'2, hadd, δ, d2]
      cases x 2 <;> cases x' 2 <;> cases r 1 <;> cases r 2 <;> rfl
    · simp only [refreshM2Fun, hx2, hr1, hr2, hx'2, hr'1, hr'2, hadd, δ, d2]
      cases x 2 <;> cases x' 2 <;> cases r 1 <;> cases r 2 <;> rfl
    · simp only [refreshM2Fun, hx2, hr1, hr2, hx'2, hr'1, hr'2, hadd, δ, d2]
      cases x 2 <;> cases x' 2 <;> cases r 1 <;> cases r 2 <;> rfl
    · simp only [refreshM2Fun, hx2, hr1, hr2, hx'2, hr'1, hr'2, hadd, δ, d2]
      cases x 2 <;> cases x' 2 <;> cases r 1 <;> cases r 2 <;> rfl

/-- Non-degeneracy of `refreshM2`: observing all three output shares `(c₀₂, c₁₂, c₂₂)` reveals
the secret `a₀ ⊕ a₁ ⊕ a₂` and is therefore NOT `2`-simulatable. -/
theorem refreshM2_outputs_not_two_simulatable :
    ¬ SimulatableWith (refreshM2 ≫ eraseMask ({0, 1, 2} : Finset (Fin 9))) 2 := by
  rintro ⟨I, hI, hsim⟩
  rw [simulatableOn_iff_nonInterferingOn] at hsim
  have hne_univ : I ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hI
    omega
  have hex : ∃ j : Fin 3, j ∉ I := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext j
    simp [hall j]
  rcases hex with ⟨j, hj⟩
  let x0 : BitString 3 := 0
  let x1 : BitString 3 := fun i ↦ decide (i = j)
  have hagree : ∀ i ∈ I, x0 i = x1 i := by
    intro i hi
    have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [x0, x1, hne, Bool.zero_eq_false]
  have hkern := hsim x0 x1 hagree
  let O : Finset (Fin 9) := {0, 1, 2}
  have hOcard : O.card = 3 := by decide
  let xor3 : BitString O.card → Bool := fun y ↦
    y ⟨0, by omega⟩ ^^ y ⟨1, by omega⟩ ^^ y ⟨2, by omega⟩
  have hmap := congrArg (fun p ↦ p.map xor3) hkern
  have hOemb :
      O.orderEmbOfFin rfl ⟨0, by omega⟩ = 0 ∧
      O.orderEmbOfFin rfl ⟨1, by omega⟩ = 1 ∧
      O.orderEmbOfFin rfl ⟨2, by omega⟩ = 2 := by
    have hlt01 : O.orderEmbOfFin rfl ⟨0, by omega⟩ < O.orderEmbOfFin rfl ⟨1, by omega⟩ :=
      (O.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hlt12 : O.orderEmbOfFin rfl ⟨1, by omega⟩ < O.orderEmbOfFin rfl ⟨2, by omega⟩ :=
      (O.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hm0 : O.orderEmbOfFin rfl ⟨0, by omega⟩ ∈ O := Finset.orderEmbOfFin_mem O rfl _
    have hm1 : O.orderEmbOfFin rfl ⟨1, by omega⟩ ∈ O := Finset.orderEmbOfFin_mem O rfl _
    have hm2 : O.orderEmbOfFin rfl ⟨2, by omega⟩ ∈ O := Finset.orderEmbOfFin_mem O rfl _
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
    rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;>
      rcases hm2 with h2 | h2 | h2 <;>
      (try exact ⟨h0, h1, h2⟩) <;>
      (simp only [O, h0, h1, h2] at hlt01 hlt12;
        first | exact absurd hlt01 (by decide) | exact absurd hlt12 (by decide))
  have heval : ∀ u : BitString 3,
      ((refreshM2 ≫ eraseMask O).toKernel u).map xor3 = PMF.pure (u 0 ^^ u 1 ^^ u 2) := by
    intro u
    simp only [FinProbVectR.comp_toKernel, refreshM2, FinProbVectR.ofCircuit_toKernel,
      randomizedKernel_apply, eraseMask_toKernel, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
    have hconst : (fun r : BitString 3 ↦
        PMF.pure (xor3 (subBitProj O (refreshM2Fun (bitAppend u r))))) =
        fun _ ↦ PMF.pure (u 0 ^^ u 1 ^^ u 2) := by
      funext r
      congr 1
      simp only [xor3, subBitProj_apply, hOemb.1, hOemb.2.1, hOemb.2.2]
      rw [refreshM2_correct]
      simp [bitAppend_apply]
    rw [hconst, PMF.bind_const]
  rw [heval x0, heval x1] at hmap
  have hval := congrArg (fun p : PMF Bool ↦ p false) hmap
  have hx0xor : (x0 0 ^^ x0 1 ^^ x0 2) = false := by simp [x0, Bool.zero_eq_false]
  have hx1xor : (x1 0 ^^ x1 1 ^^ x1 2) = true := by
    fin_cases j <;> decide
  rw [hx0xor, hx1xor, PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ (by decide)] at hval
  exact one_ne_zero hval

end Papers.arxiv_2303_00580
