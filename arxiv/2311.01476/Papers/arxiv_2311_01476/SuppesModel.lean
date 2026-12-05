module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, "Applications of the Theory
   of Aggregated Markov Processes in Stochastic Learning Theory", arXiv:2311.01476 (v1),
   https://arxiv.org/abs/2311.01476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01476.AggregatedMarkov
public import Papers.arxiv_2311_01476.Defs

/-!
# Application of Burke–Rosenblatt Lumpability to the Suppes Pattern Learning Model

This module formalizes the discrete-location adaptation of Patrick Suppes's (1959) continuous
pattern learning model and proves that reducing the joint state-event process from
$(X_n, S_n, Y_n, Z_n)$ to $(X_n, S_n, Z_n)$ by dropping the subject's prediction $Y_n$ preserves
the Markov property via Burke and Rosenblatt's (1958) lumpability criterion, following Fangyuan
Lin, *Applications of the Theory of Aggregated Markov Processes in Stochastic Learning Theory*
(`arXiv:2311.01476v1`), Section 2 (`main.tex:166-188`).

## Main definitions

* `Papers.«arxiv-2311.01476».uniformStimulusMeasure`, `suppesEventKernel`,
  `suppesReducedEventKernel`: uniform stimulus distribution on $S$ and trial outcome kernels.
* `Papers.«arxiv-2311.01476».suppesRandomSystem`, `suppesReducedRandomSystem`, `suppesFullKernel`,
  `suppesReducedKernel`: random systems with complete connections and one-step state-event
  transition kernels for the full and reduced Suppes pattern models.

## Main results

* `Papers.«arxiv-2311.01476».suppesEventKernel_map_fst`,
  `Papers.«arxiv-2311.01476».suppesEventKernel_cond_stimulus_pred`,
  `Papers.«arxiv-2311.01476».suppesEventKernel_cond_stimulus_pred_spot`: uniform $1/|S|$ stimulus
  marginal, conditional prediction distribution $\lambda_s(x_s)$, and conditional illuminated-spot
  distribution $\pi(y)$.
* `Papers.«arxiv-2311.01476».suppesFullKernel_eq_of_suppesProj_eq`,
  `Papers.«arxiv-2311.01476».isBurkeRosenblattLumpable_suppesFullKernel`,
  `Papers.«arxiv-2311.01476».lumpedKernel_suppesFullKernel`,
  `Papers.«arxiv-2311.01476».suppes_reduced_aggregated_markov`,
  `Papers.«arxiv-2311.01476».isMarkovChain_suppes_reduced`,
  `Papers.«arxiv-2311.01476».suppes_reduced_cond_eq_chain`: preservation of Markovianity under
  projection from $(x, s, y, z)$ to $(x, s, z)$.

## Source correspondence

* Section 2 (`main.tex:166-188`): `uniformStimulusMeasure`, `suppesEventKernel`,
  `suppesEventKernel_cond_stimulus_pred`, `suppesEventKernel_cond_stimulus_pred_spot`,
  `suppesRandomSystem`, `suppesFullKernel`, `suppes_stateEventChainLaw_ae_update`,
  `suppes_stateEventChainLaw_stimulus_law`, `isBurkeRosenblattLumpable_suppesFullKernel`,
  `lumpedKernel_suppesFullKernel`, `suppes_reduced_aggregated_markov`,
  `isMarkovChain_suppes_reduced`, `suppes_reduced_cond_eq_chain`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2311_01476

/-! ### Uniform Stimulus Distribution and Trial Kernels (`main.tex:169-174, 185`) -/

/-- The uniform probability measure $\frac{1}{|S|} \sum_{s \in S} \delta_s$ on a finite stimulus
pattern set $S$, representing uniform random stimulus sampling on each trial (`main.tex:171`). -/
def uniformStimulusMeasure (S : Type*) [Fintype S] [MeasurableSpace S] : Measure S :=
  (Fintype.card S : ℝ≥0∞)⁻¹ • ∑ s : S, Measure.dirac s

/-- Explicit formula for `uniformStimulusMeasure`. -/
theorem uniformStimulusMeasure_def (S : Type*) [Fintype S] [MeasurableSpace S] :
    uniformStimulusMeasure S = (Fintype.card S : ℝ≥0∞)⁻¹ • ∑ s : S, Measure.dirac s := by rfl

/-- Evaluation of `uniformStimulusMeasure S` on any set $A \subseteq S$. -/
theorem uniformStimulusMeasure_apply {S : Type*} [Fintype S] [MeasurableSpace S] (A : Set S) :
    uniformStimulusMeasure S A = (Fintype.card S : ℝ≥0∞)⁻¹ * ∑ s : S, Measure.dirac s A := by
  rw [uniformStimulusMeasure, smul_apply, sum_apply, smul_eq_mul]

/-- Each stimulus pattern $s \in S$ is sampled with probability $\frac{1}{|S|} = \frac{1}{N}$ under
`uniformStimulusMeasure S` (`main.tex:171`). -/
@[simp]
theorem uniformStimulusMeasure_singleton {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (s : S) :
    uniformStimulusMeasure S {s} = (Fintype.card S : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformStimulusMeasure_apply]
  have hsum : (∑ t : S, Measure.dirac t ({s} : Set S)) = 1 := by
    simp [Measure.dirac_apply' _ (measurableSet_singleton s), Set.indicator_singleton]
  rw [hsum, mul_one]

instance {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] :
    IsProbabilityMeasure (uniformStimulusMeasure S) where
  measure_univ := by
    rw [uniformStimulusMeasure_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

variable {S Y : Type*} [MeasurableSpace Y]

/-- For a fixed stimulus pattern $s \in S$ and response kernel family $\lambda : S \to
\mathrm{Kernel}\ Y\ Y$, `suppesPredKernel lam s` is the Markov kernel $x \mapsto \lambda_s(x_s)$. -/
def suppesPredKernel (lam : S → Kernel Y Y) (s : S) : Kernel (S → Y) Y :=
  (lam s).comap (fun x : S → Y ↦ x s) (measurable_pi_apply s)

/-- Evaluating `suppesPredKernel lam s` at learning state $x : S \to Y$ yields $\lambda_s(x_s)$. -/
@[simp]
theorem suppesPredKernel_apply (lam : S → Kernel Y Y) (s : S) (x : S → Y) :
    suppesPredKernel lam s x = lam s (x s) := by rfl

instance (lam : S → Kernel Y Y) (s : S) [IsMarkovKernel (lam s)] :
    IsMarkovKernel (suppesPredKernel lam s) := by rw [suppesPredKernel]; infer_instance

/-- The composite kernel $\pi \circ_{\mathrm{k}} \mathrm{suppesPredKernel}\ \lambda\ s$ giving the
marginal distribution of the illuminated spot $Z_n$ given $S_n = s$ and $X_n = x$. -/
def suppesSpotKernel (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S) : Kernel (S → Y) Y :=
  pi ∘ₖ suppesPredKernel lam s

/-- Evaluating `suppesSpotKernel lam pi s` at state $x : S \to Y$ gives
$(\lambda_s(x_s)).\mathrm{bind}\ \pi$. -/
@[simp]
theorem suppesSpotKernel_apply (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S) (x : S → Y) :
    suppesSpotKernel lam pi s x = (lam s (x s)).bind pi := by rfl

instance (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S)
    [IsMarkovKernel (lam s)] [IsMarkovKernel pi] :
    IsMarkovKernel (suppesSpotKernel lam pi s) := by rw [suppesSpotKernel]; infer_instance

/-- The joint kernel of $(Y_n, Z_n) \in Y \times Y$ given $S_n = s$ and $X_n = x$, where
$Y_n \sim \lambda_s(x_s, dy)$ and $Z_n \mid Y_n = y \sim \pi(y, dz)$. -/
def suppesPredSpotKernel (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S) :
    Kernel (S → Y) (Y × Y) :=
  (Kernel.id ×ₖ pi) ∘ₖ suppesPredKernel lam s

instance (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S)
    [IsMarkovKernel (lam s)] [IsMarkovKernel pi] :
    IsMarkovKernel (suppesPredSpotKernel lam pi s) := by rw [suppesPredSpotKernel]; infer_instance

/-- At learning state $x : S \to Y$, `suppesPredSpotKernel lam pi s x` is
$\lambda_s(x_s) \otimes_{\mathrm{m}} \pi$. -/
@[simp]
theorem suppesPredSpotKernel_apply (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S)
    [IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) :
    suppesPredSpotKernel lam pi s x = (lam s (x s)) ⊗ₘ pi := by
  ext A hA
  rw [suppesPredSpotKernel, Kernel.comp_apply' _ _ _ hA, suppesPredKernel_apply,
    Measure.compProd_apply hA]
  exact lintegral_congr fun y ↦ by rw [Kernel.id_prod_apply' _ _ hA]

/-- The second-coordinate ($Z_n$) marginal of `suppesPredSpotKernel lam pi s` is
`suppesSpotKernel lam pi s`. -/
@[simp]
theorem suppesPredSpotKernel_map_snd (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S)
    [IsMarkovKernel pi] :
    (suppesPredSpotKernel lam pi s).map Prod.snd = suppesSpotKernel lam pi s := by
  rw [suppesPredSpotKernel, ← Kernel.snd_eq, Kernel.snd_comp, Kernel.snd_prod, suppesSpotKernel]

variable [MeasurableSpace S]

/-- The conditional trial event kernel on $(S \to Y) \to S \times Y \times Y$ given that stimulus
pattern $s \in S$ is sampled: $S_n = s$ and $(Y_n, Z_n) \sim \mathrm{suppesPredSpotKernel}$. -/
def suppesBranchKernel (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S) :
    Kernel (S → Y) (S × Y × Y) :=
  Kernel.const (S → Y) (Measure.dirac s) ×ₖ suppesPredSpotKernel lam pi s

instance (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S)
    [IsMarkovKernel (lam s)] [IsMarkovKernel pi] :
    IsMarkovKernel (suppesBranchKernel lam pi s) := by rw [suppesBranchKernel]; infer_instance

/-- At learning state $x : S \to Y$, `suppesBranchKernel lam pi s x` is
$\delta_s \times (\lambda_s(x_s) \otimes_{\mathrm{m}} \pi)$. -/
@[simp]
theorem suppesBranchKernel_apply (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S)
    [IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) :
    suppesBranchKernel lam pi s x = (Measure.dirac s).prod ((lam s (x s)) ⊗ₘ pi) := by
  rw [suppesBranchKernel, Kernel.prod_apply, Kernel.const_apply, suppesPredSpotKernel_apply]

/-- The conditional reduced trial event kernel on $(S \to Y) \to S \times Y$ given that stimulus
pattern $s \in S$ is sampled: $S_n = s$ and $Z_n \sim \mathrm{suppesSpotKernel}$. -/
def suppesReducedBranchKernel (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S) :
    Kernel (S → Y) (S × Y) :=
  Kernel.const (S → Y) (Measure.dirac s) ×ₖ suppesSpotKernel lam pi s

instance (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S)
    [IsMarkovKernel (lam s)] [IsMarkovKernel pi] :
    IsMarkovKernel (suppesReducedBranchKernel lam pi s) := by
  rw [suppesReducedBranchKernel]; infer_instance

/-- At learning state $x : S \to Y$, `suppesReducedBranchKernel lam pi s x` is
$\delta_s \times ((\lambda_s(x_s)).\mathrm{bind}\ \pi)$. -/
@[simp]
theorem suppesReducedBranchKernel_apply (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S)
    [IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) :
    suppesReducedBranchKernel lam pi s x = (Measure.dirac s).prod ((lam s (x s)).bind pi) := by
  rw [suppesReducedBranchKernel, Kernel.prod_apply, Kernel.const_apply, suppesSpotKernel_apply]

/-- Pushing `suppesBranchKernel lam pi s` forward along `suppesEventProj` yields
`suppesReducedBranchKernel lam pi s`. -/
@[simp]
theorem suppesBranchKernel_map_suppesEventProj (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S)
    [IsMarkovKernel (lam s)] [IsMarkovKernel pi] :
    (suppesBranchKernel lam pi s).map suppesEventProj = suppesReducedBranchKernel lam pi s := by
  rw [suppesBranchKernel, suppesEventProj_eq_prodMap,
    ← Kernel.map_prod_map _ _ measurable_id measurable_snd,
    Kernel.map_id, suppesPredSpotKernel_map_snd, suppesReducedBranchKernel]

private theorem suppesBranchKernel_apply_map_suppesEventProj (lam : S → Kernel Y Y)
    (pi : Kernel Y Y) (s : S) [IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) :
    (suppesBranchKernel lam pi s x).map suppesEventProj = suppesReducedBranchKernel lam pi s x := by
  rw [← Kernel.map_apply _ measurable_suppesEventProj, suppesBranchKernel_map_suppesEventProj]

private theorem suppesBranchKernel_apply_map_fst (lam : S → Kernel Y Y) (pi : Kernel Y Y) (s : S)
    [IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) :
    (suppesBranchKernel lam pi s x).map Prod.fst = Measure.dirac s := by
  rw [← Kernel.map_apply _ measurable_fst, ← Kernel.fst_eq, suppesBranchKernel, Kernel.fst_prod,
    Kernel.const_apply]

private theorem suppesReducedBranchKernel_apply_map_fst (lam : S → Kernel Y Y) (pi : Kernel Y Y)
    (s : S) [IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) :
    (suppesReducedBranchKernel lam pi s x).map Prod.fst = Measure.dirac s := by
  rw [← Kernel.map_apply _ measurable_fst, ← Kernel.fst_eq, suppesReducedBranchKernel,
    Kernel.fst_prod, Kernel.const_apply]

private theorem map_smul_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (I : Finset ι) (c : ℝ≥0∞) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (c • ∑ i ∈ I, μ i).map f = c • ∑ i ∈ I, (μ i).map f := by
  ext B hB; simp [Measure.map_apply hf hB, smul_apply, sum_apply]

/-- The trial event Markov kernel $P : \mathrm{Kernel}\ (S \to Y)\ (S \times Y \times Y)$ of the
Suppes pattern model (`main.tex:169-174`): given learning state $x : S \to Y$, $s \in S$ is sampled
uniformly with probability $1/|S|$, $y \sim \lambda_s(x_s, dy)$, and $z \sim \pi(y, dz)$. -/
def suppesEventKernel [Fintype S] (lam : S → Kernel Y Y) (pi : Kernel Y Y) :
    Kernel (S → Y) (S × Y × Y) where
  toFun x := (Fintype.card S : ℝ≥0∞)⁻¹ • ∑ s : S, suppesBranchKernel lam pi s x
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    simp_rw [smul_apply, sum_apply, smul_eq_mul]
    exact (Finset.measurable_sum _ fun s _ ↦
      (suppesBranchKernel lam pi s).measurable_coe hA).const_mul _

/-- Explicit formula for `suppesEventKernel` at a learning state $x : S \to Y$. -/
theorem suppesEventKernel_apply [Fintype S] (lam : S → Kernel Y Y) (pi : Kernel Y Y) (x : S → Y) :
    suppesEventKernel lam pi x =
      (Fintype.card S : ℝ≥0∞)⁻¹ • ∑ s : S, suppesBranchKernel lam pi s x := by rfl

instance [Fintype S] [Nonempty S] (lam : S → Kernel Y Y) (pi : Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] [IsMarkovKernel pi] :
    IsMarkovKernel (suppesEventKernel lam pi) where
  isProbabilityMeasure x := ⟨by
    rw [suppesEventKernel_apply, smul_apply, sum_apply, smul_eq_mul]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)⟩

/-- The reduced trial event Markov kernel on $(S \to Y) \to S \times Y$ obtained by averaging
`suppesReducedBranchKernel lam pi s` uniformly over $s \in S$. -/
def suppesReducedEventKernel [Fintype S] (lam : S → Kernel Y Y) (pi : Kernel Y Y) :
    Kernel (S → Y) (S × Y) where
  toFun x := (Fintype.card S : ℝ≥0∞)⁻¹ • ∑ s : S, suppesReducedBranchKernel lam pi s x
  measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
    simp_rw [smul_apply, sum_apply, smul_eq_mul]
    exact (Finset.measurable_sum _ fun s _ ↦
      (suppesReducedBranchKernel lam pi s).measurable_coe hA).const_mul _

/-- Explicit formula for `suppesReducedEventKernel` at a learning state $x : S \to Y$. -/
theorem suppesReducedEventKernel_apply [Fintype S] (lam : S → Kernel Y Y) (pi : Kernel Y Y)
    (x : S → Y) :
    suppesReducedEventKernel lam pi x =
      (Fintype.card S : ℝ≥0∞)⁻¹ • ∑ s : S, suppesReducedBranchKernel lam pi s x := by rfl

instance [Fintype S] [Nonempty S] (lam : S → Kernel Y Y) (pi : Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] [IsMarkovKernel pi] :
    IsMarkovKernel (suppesReducedEventKernel lam pi) where
  isProbabilityMeasure x := ⟨by
    rw [suppesReducedEventKernel_apply, smul_apply, sum_apply, smul_eq_mul]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)⟩

/-- Under `suppesEventKernel lam pi x`, the marginal distribution of the sampled stimulus pattern
$S_n$ is always `uniformStimulusMeasure S`, independent of $x$ (`main.tex:171, 185`). -/
@[simp]
theorem suppesEventKernel_map_fst [Fintype S] (lam : S → Kernel Y Y) (pi : Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) :
    (suppesEventKernel lam pi x).map Prod.fst = uniformStimulusMeasure S := by
  rw [suppesEventKernel_apply, map_smul_sum_measure _ _ _ measurable_fst]
  simp_rw [suppesBranchKernel_apply_map_fst]; rfl

/-- Under `suppesReducedEventKernel lam pi x`, the marginal distribution of $S_n$ is always
`uniformStimulusMeasure S`. -/
@[simp]
theorem suppesReducedEventKernel_map_fst [Fintype S] (lam : S → Kernel Y Y) (pi : Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) :
    (suppesReducedEventKernel lam pi x).map Prod.fst = uniformStimulusMeasure S := by
  rw [suppesReducedEventKernel_apply, map_smul_sum_measure _ _ _ measurable_fst]
  simp_rw [suppesReducedBranchKernel_apply_map_fst]; rfl

/-- Pushing `suppesEventKernel lam pi x` forward along `suppesEventProj` (dropping the subject's
prediction $Y_n$) gives `suppesReducedEventKernel lam pi x`. -/
@[simp]
theorem suppesEventKernel_map_suppesEventProj [Fintype S] (lam : S → Kernel Y Y)
    (pi : Kernel Y Y) [∀ s, IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) :
    (suppesEventKernel lam pi x).map suppesEventProj = suppesReducedEventKernel lam pi x := by
  rw [suppesEventKernel_apply, map_smul_sum_measure _ _ _ measurable_suppesEventProj]
  simp_rw [suppesBranchKernel_apply_map_suppesEventProj]; rfl

/-- At the kernel level, `(suppesEventKernel lam pi).map suppesEventProj` equals
`suppesReducedEventKernel lam pi`. -/
@[simp]
theorem suppesEventKernel_kernel_map_suppesEventProj [Fintype S] (lam : S → Kernel Y Y)
    (pi : Kernel Y Y) [∀ s, IsMarkovKernel (lam s)] [IsMarkovKernel pi] :
    (suppesEventKernel lam pi).map suppesEventProj = suppesReducedEventKernel lam pi := by
  ext x; rw [Kernel.map_apply _ measurable_suppesEventProj, suppesEventKernel_map_suppesEventProj]

/-- Pushing $\mu_0 \otimes_{\mathrm{m}} \mathrm{suppesEventKernel}\ \lambda\ \pi$ forward along
`suppesProj` gives $\mu_0 \otimes_{\mathrm{m}} \mathrm{suppesReducedEventKernel}\ \lambda\ \pi$. -/
theorem compProd_suppesEventKernel_map_suppesProj [Fintype S] [Nonempty S]
    (μ₀ : Measure (S → Y)) [SFinite μ₀] (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] :
    (μ₀ ⊗ₘ suppesEventKernel lam pi).map suppesProj =
      μ₀ ⊗ₘ suppesReducedEventKernel lam pi := by
  ext A hA
  rw [Measure.map_apply measurable_suppesProj hA,
    Measure.compProd_apply (measurable_suppesProj hA), Measure.compProd_apply hA]
  refine lintegral_congr fun x ↦ ?_
  rw [← suppesEventKernel_map_suppesEventProj lam pi x,
    Measure.map_apply measurable_suppesEventProj (measurable_prodMk_left hA)]
  have hpre : Prod.mk x ⁻¹' (suppesProj ⁻¹' A) = suppesEventProj ⁻¹' (Prod.mk x ⁻¹' A) := by
    ext e; simp [suppesProj_apply, suppesEventProj_apply]
  rw [hpre]

/-! ### Conditional Stimulus, Prediction, and Outcome Laws (`main.tex:169-174`) -/

section SuppesConditional

/-- Conditioning `suppesEventKernel lam pi x` on sampling stimulus pattern $s$ yields
$\delta_s \times (\lambda_s(x_s) \otimes_{\mathrm{m}} \pi)$. -/
theorem suppesEventKernel_cond_stimulus [Fintype S] [Nonempty S]
    [MeasurableSingletonClass S] (lam : S → Kernel Y Y) (pi : Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) (s : S) :
    (suppesEventKernel lam pi x)[|{e | e.1 = s}] =
      (Measure.dirac s).prod ((lam s (x s)) ⊗ₘ pi) := by
  classical
  have hS : MeasurableSet ({e : S × Y × Y | e.1 = s}) :=
    (measurableSet_singleton s).preimage measurable_fst
  have hmass : (suppesEventKernel lam pi x) {e : S × Y × Y | e.1 = s} =
      (Fintype.card S : ℝ≥0∞)⁻¹ := by
    rw [show {e : S × Y × Y | e.1 = s} = Prod.fst ⁻¹' {s} from rfl,
      ← Measure.map_apply measurable_fst (measurableSet_singleton s),
      suppesEventKernel_map_fst, uniformStimulusMeasure_singleton]
  ext B hB
  rw [cond_apply hS, hmass, suppesEventKernel_apply, smul_apply, sum_apply, smul_eq_mul]
  have hsum : (∑ t : S, suppesBranchKernel lam pi t x ({e | e.1 = s} ∩ B)) =
      ((Measure.dirac s).prod ((lam s (x s)) ⊗ₘ pi)) B := by
    rw [Finset.sum_eq_single s]
    · rw [suppesBranchKernel_apply, Measure.prod_apply (hS.inter hB),
        Measure.prod_apply hB, lintegral_dirac' _ (measurable_measure_prodMk_left (hS.inter hB)),
        lintegral_dirac' _ (measurable_measure_prodMk_left hB)]
      congr 1
      ext yz; simp
    · intro t _ hts
      rw [suppesBranchKernel_apply, Measure.prod_apply (hS.inter hB),
        lintegral_dirac' _ (measurable_measure_prodMk_left (hS.inter hB))]
      have hempty : Prod.mk t ⁻¹' ({e : S × Y × Y | e.1 = s} ∩ B) = ∅ := by
        ext yz; simp [hts]
      rw [hempty, measure_empty]
    · intro hs; exact False.elim (hs (Finset.mem_univ s))
  rw [hsum, ← mul_assoc, inv_inv,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

/-- Given $X_n = x$ and $S_n = s$, the conditional distribution of the subject's prediction $Y_n$
under `suppesEventKernel lam pi x` equals $\lambda_s(x_s)$ (`main.tex:172`). -/
@[simp]
theorem suppesEventKernel_cond_stimulus_pred [Fintype S] [Nonempty S]
    [MeasurableSingletonClass S] (lam : S → Kernel Y Y) (pi : Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) (s : S) :
    ((suppesEventKernel lam pi x)[|{e | e.1 = s}]).map (fun e ↦ e.2.1) = lam s (x s) := by
  rw [suppesEventKernel_cond_stimulus,
    show (fun e : S × Y × Y ↦ e.2.1) = Prod.fst ∘ Prod.snd from rfl,
    ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  exact Measure.fst_compProd (lam s (x s)) pi

/-- Given $X_n = x$ and $S_n = s$, the conditional distribution of the illuminated spot $Z_n$
under `suppesEventKernel lam pi x` equals $(\lambda_s(x_s)).\mathrm{bind}\ \pi$. -/
@[simp]
theorem suppesEventKernel_cond_stimulus_spot [Fintype S] [Nonempty S]
    [MeasurableSingletonClass S] (lam : S → Kernel Y Y) (pi : Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) (s : S) :
    ((suppesEventKernel lam pi x)[|{e | e.1 = s}]).map (fun e ↦ e.2.2) =
      (lam s (x s)).bind pi := by
  rw [suppesEventKernel_cond_stimulus,
    show (fun e : S × Y × Y ↦ e.2.2) = Prod.snd ∘ Prod.snd from rfl,
    ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  exact Measure.snd_compProd (lam s (x s)) pi

/-- Given $X_n = x$, $S_n = s$, and prediction $Y_n = y$ (with positive conditional density), the
conditional distribution of the illuminated spot $Z_n$ equals $\pi(y)$ (`main.tex:173`). -/
theorem suppesEventKernel_cond_stimulus_pred_spot [Fintype S] [Nonempty S]
    [MeasurableSingletonClass S] [MeasurableSingletonClass Y] (lam : S → Kernel Y Y)
    (pi : Kernel Y Y) [∀ s, IsMarkovKernel (lam s)] [IsMarkovKernel pi] (x : S → Y) (s : S)
    (y : Y) (hy : lam s (x s) {y} ≠ 0) :
    ((suppesEventKernel lam pi x)[|{e | e.1 = s ∧ e.2.1 = y}]).map (fun e ↦ e.2.2) = pi y := by
  classical
  have hS : MeasurableSet ({e : S × Y × Y | e.1 = s ∧ e.2.1 = y}) :=
    ((measurableSet_singleton s).preimage measurable_fst).inter
      ((measurableSet_singleton y).preimage (measurable_fst.comp measurable_snd))
  have hprod : ∀ {D : Set Y}, MeasurableSet D →
      (suppesEventKernel lam pi x) ({s} ×ˢ ({y} ×ˢ D)) =
        (Fintype.card S : ℝ≥0∞)⁻¹ * (lam s (x s) {y} * pi y D) := by
    intro D hD
    rw [suppesEventKernel_apply, smul_apply, sum_apply, smul_eq_mul]
    have hsum : (∑ t : S, suppesBranchKernel lam pi t x ({s} ×ˢ ({y} ×ˢ D))) =
        suppesBranchKernel lam pi s x ({s} ×ˢ ({y} ×ˢ D)) := by
      rw [Finset.sum_eq_single s]
      · intro t _ hts
        rw [suppesBranchKernel_apply, Measure.prod_prod,
          Measure.dirac_apply' _ (measurableSet_singleton s),
          Set.indicator_of_notMem (by simp [hts]), zero_mul]
      · intro hs; exact False.elim (hs (Finset.mem_univ s))
    rw [hsum, suppesBranchKernel_apply, Measure.prod_prod]
    have hdir : Measure.dirac s ({s} : Set S) = 1 := by simp
    rw [hdir, one_mul, Measure.compProd_apply ((measurableSet_singleton y).prod hD)]
    have hlin : (∫⁻ y', pi y' (Prod.mk y' ⁻¹' ({y} ×ˢ D)) ∂(lam s (x s))) =
        lam s (x s) {y} * pi y D := by
      have hfn : (fun y' ↦ pi y' (Prod.mk y' ⁻¹' ({y} ×ˢ D))) =
          ({y} : Set Y).indicator (fun _ ↦ pi y D) := by
        ext y'
        by_cases hy' : y' = y
        · subst hy'
          have hpre : Prod.mk y' ⁻¹' ({y'} ×ˢ D) = D := by ext z; simp
          simp [hpre]
        · have hpre : Prod.mk y' ⁻¹' ({y} ×ˢ D) = ∅ := by ext z; simp [hy']
          simp [hpre, hy']
      rw [hfn, lintegral_indicator (measurableSet_singleton y), setLIntegral_const, mul_comm]
    rw [hlin]
  have hset_eq : {e : S × Y × Y | e.1 = s ∧ e.2.1 = y} = {s} ×ˢ ({y} ×ˢ Set.univ) := by
    ext ⟨a, b, c⟩; simp
  ext C hC
  have hmeas : Measurable (fun e : S × Y × Y ↦ e.2.2) := measurable_snd.comp measurable_snd
  rw [Measure.map_apply hmeas hC, cond_apply hS]
  have hinter : {e : S × Y × Y | e.1 = s ∧ e.2.1 = y} ∩ (fun e ↦ e.2.2) ⁻¹' C =
      {s} ×ˢ ({y} ×ˢ C) := by
    ext ⟨a, b, c⟩; simp [and_assoc]
  rw [hinter, hset_eq, hprod MeasurableSet.univ, hprod hC, measure_univ, mul_one]
  have hcard0 : (Fintype.card S : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hcard_top : (Fintype.card S : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [Fintype.card_ne_zero]
  have hy_top : lam s (x s) {y} ≠ ⊤ := measure_ne_top _ _
  rw [← mul_assoc ((Fintype.card S : ℝ≥0∞)⁻¹) (lam s (x s) {y}) (pi y C), ← mul_assoc,
    ENNReal.inv_mul_cancel (mul_ne_zero hcard0 hy) (ENNReal.mul_ne_top hcard_top hy_top),
    one_mul]

end SuppesConditional

/-! ### Random Systems with Complete Connections and Lumpability (`main.tex:175-188`) -/

variable [Fintype S] [Nonempty S] [DecidableEq S] [MeasurableSingletonClass S]

/-- The full Suppes pattern learning model packaged as a `RandomSystemCompleteConnection` on state
space $S \to Y$ and trial event space $S \times Y \times Y$. -/
def suppesRandomSystem (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] :
    RandomSystemCompleteConnection (S → Y) (S × Y × Y) where
  kernel := suppesEventKernel lam pi
  update := suppesUpdate
  measurable_update := measurable_uncurry_suppesUpdate

/-- The reduced Suppes pattern learning model packaged as a `RandomSystemCompleteConnection` on
state space $S \to Y$ and reduced trial event space $S \times Y$. -/
def suppesReducedRandomSystem (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] :
    RandomSystemCompleteConnection (S → Y) (S × Y) where
  kernel := suppesReducedEventKernel lam pi
  update := suppesReducedUpdate
  measurable_update := measurable_uncurry_suppesReducedUpdate

/-- The one-step state transition kernel on $S \to Y$ of the full Suppes model coincides with that
of the reduced Suppes model. -/
theorem suppesRandomSystem_stateKernel_eq_reduced (lam : S → Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] :
    (suppesRandomSystem lam pi).stateKernel = (suppesReducedRandomSystem lam pi).stateKernel := by
  ext x B hB
  rw [RandomSystemCompleteConnection.stateKernel_apply,
    RandomSystemCompleteConnection.stateKernel_apply]
  have hk1 : (suppesRandomSystem lam pi).kernel x = suppesEventKernel lam pi x := rfl
  have hk2 : (suppesReducedRandomSystem lam pi).kernel x =
      suppesReducedEventKernel lam pi x := rfl
  have hu1 : (suppesRandomSystem lam pi).update x = suppesReducedUpdate x ∘ suppesEventProj := by
    funext e
    change suppesUpdate x e = suppesReducedUpdate x (suppesEventProj e)
    rw [suppesUpdate_eq_suppesReducedUpdate, suppesEventProj_apply]
  have hu2 : (suppesReducedRandomSystem lam pi).update x = suppesReducedUpdate x := rfl
  rw [hk1, hk2, hu1, hu2]
  have hmeas : Measurable (suppesReducedUpdate x) :=
    measurable_uncurry_suppesReducedUpdate.comp measurable_prodMk_left
  rw [← Measure.map_map hmeas measurable_suppesEventProj, suppesEventKernel_map_suppesEventProj]

/-- The one-step transition kernel on the full state-event space
$(S \to Y) \times (S \times Y \times Y)$ induced by `suppesRandomSystem lam pi`. -/
def suppesFullKernel (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] :
    Kernel ((S → Y) × (S × Y × Y)) ((S → Y) × (S × Y × Y)) :=
  (suppesRandomSystem lam pi).stateEventKernel

/-- Explicit formula for `suppesFullKernel`. -/
theorem suppesFullKernel_def (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] :
    suppesFullKernel lam pi = (suppesRandomSystem lam pi).stateEventKernel := by rfl

instance (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] :
    IsMarkovKernel (suppesFullKernel lam pi) := by rw [suppesFullKernel]; infer_instance

/-- At $p = (x, e)$, `suppesFullKernel lam pi p` is the product of the point mass at the updated
state `suppesUpdate x e` and `suppesEventKernel lam pi (suppesUpdate x e)`. -/
theorem suppesFullKernel_apply (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] (p : (S → Y) × (S × Y × Y)) :
    suppesFullKernel lam pi p =
      (Measure.dirac (suppesUpdate p.1 p.2)).prod
        (suppesEventKernel lam pi (suppesUpdate p.1 p.2)) := by
  ext A hA
  rw [suppesFullKernel, RandomSystemCompleteConnection.stateEventKernel_apply,
    Measure.compProd_apply hA, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hA),
    Measure.prod_apply hA, lintegral_dirac' _ (measurable_measure_prodMk_left hA)]
  rfl

/-- The one-step transition kernel on the reduced state-event space $(S \to Y) \times (S \times Y)$
induced by `suppesReducedRandomSystem lam pi`. -/
def suppesReducedKernel (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] :
    Kernel ((S → Y) × (S × Y)) ((S → Y) × (S × Y)) :=
  (suppesReducedRandomSystem lam pi).stateEventKernel

/-- Explicit formula for `suppesReducedKernel`. -/
theorem suppesReducedKernel_def (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] :
    suppesReducedKernel lam pi = (suppesReducedRandomSystem lam pi).stateEventKernel := by rfl

instance (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] :
    IsMarkovKernel (suppesReducedKernel lam pi) := by rw [suppesReducedKernel]; infer_instance

/-- At $q = (x, r)$, `suppesReducedKernel lam pi q` is the product of
$\delta_{\mathrm{suppesReducedUpdate}\ x\ r}$ and `suppesReducedEventKernel lam pi` at that updated
state. -/
theorem suppesReducedKernel_apply (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)]
    (pi : Kernel Y Y) [IsMarkovKernel pi] (q : (S → Y) × (S × Y)) :
    suppesReducedKernel lam pi q =
      (Measure.dirac (suppesReducedUpdate q.1 q.2)).prod
        (suppesReducedEventKernel lam pi (suppesReducedUpdate q.1 q.2)) := by
  ext A hA
  rw [suppesReducedKernel, RandomSystemCompleteConnection.stateEventKernel_apply,
    Measure.compProd_apply hA, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hA),
    Measure.prod_apply hA, lintegral_dirac' _ (measurable_measure_prodMk_left hA)]
  rfl

/-- Key transition invariance (`main.tex:183-186`): if two full state-event tuples $p, p'$ have the
same reduced projection $\mathrm{suppesProj}(p) = \mathrm{suppesProj}(p')$, then their one-step
transition distributions under `suppesFullKernel lam pi` are identical. -/
theorem suppesFullKernel_eq_of_suppesProj_eq (lam : S → Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi]
    {p p' : (S → Y) × (S × Y × Y)} (h : suppesProj p = suppesProj p') :
    suppesFullKernel lam pi p = suppesFullKernel lam pi p' := by
  rw [suppesFullKernel, RandomSystemCompleteConnection.stateEventKernel_apply,
    RandomSystemCompleteConnection.stateEventKernel_apply]
  change Measure.dirac (suppesUpdate p.1 p.2) ⊗ₘ suppesEventKernel lam pi =
    Measure.dirac (suppesUpdate p'.1 p'.2) ⊗ₘ suppesEventKernel lam pi
  rw [suppesUpdate_eq_of_suppesProj_eq h]

/-- The full Suppes state-event transition kernel `suppesFullKernel lam pi` satisfies Burke and
Rosenblatt's (1958) one-step lumpability condition with respect to `suppesProj`
(`main.tex:185-187`). -/
theorem isBurkeRosenblattLumpable_suppesFullKernel (lam : S → Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] :
    IsBurkeRosenblattLumpable (suppesFullKernel lam pi) suppesProj := by
  rw [isBurkeRosenblattLumpable_iff]
  exact fun _ _ h ↦ congrArg (fun μ ↦ μ.map suppesProj)
    (suppesFullKernel_eq_of_suppesProj_eq lam pi h)

/-- The aggregating projection `suppesProj` intertwines `suppesFullKernel lam pi` with
`(suppesReducedRandomSystem lam pi).stateEventKernel`. -/
theorem suppesFullKernel_map_suppesProj (lam : S → Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi]
    (p : (S → Y) × (S × Y × Y)) :
    (suppesFullKernel lam pi p).map suppesProj =
      (suppesReducedRandomSystem lam pi).stateEventKernel (suppesProj p) := by
  rw [suppesFullKernel_apply, ← suppesReducedKernel_def, suppesReducedKernel_apply,
    suppesProj_eq_prodMap, ← Measure.map_prod_map _ _ measurable_id measurable_suppesEventProj,
    Measure.map_id, suppesEventKernel_map_suppesEventProj,
    suppesUpdate_eq_suppesReducedUpdate, ← suppesEventProj_apply p.2]
  rfl

/-- The full Suppes state-event transition kernel `suppesFullKernel lam pi` also satisfies
Cameron's (1973) multi-step lumpability condition with respect to `suppesProj`. -/
theorem isCameronLumpable_suppesFullKernel (lam : S → Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] :
    IsCameronLumpable (suppesFullKernel lam pi) suppesProj :=
  isCameronLumpable_of_intertwine (suppesFullKernel lam pi)
    (suppesReducedRandomSystem lam pi).stateEventKernel measurable_suppesProj
    (suppesFullKernel_map_suppesProj lam pi)

/-- The reduced coordinate process $n \mapsto \mathrm{suppesProj}(\omega(n))$ is a homogeneous
Markov chain with transition kernel `(suppesReducedRandomSystem lam pi).stateEventKernel` relative
to `aggregatedFiltration suppesProj measurable_suppesProj`. -/
theorem isMarkovChain_suppes_reduced_stateEventKernel
    (ν : Measure ((S → Y) × (S × Y × Y))) [IsFiniteMeasure ν]
    (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] :
    IsMarkovChain (aggregatedFiltration suppesProj measurable_suppesProj)
      (fun n (ω : ℕ → (S → Y) × (S × Y × Y)) ↦ suppesProj (ω n))
      (suppesReducedRandomSystem lam pi).stateEventKernel
      (markovChainLaw ν (suppesFullKernel lam pi)) :=
  isMarkovChain_aggregatedFiltration_of_map_eq ν (suppesFullKernel lam pi)
    (suppesReducedRandomSystem lam pi).stateEventKernel measurable_suppesProj
    (suppesFullKernel_map_suppesProj lam pi)

/-- Starting from any finite initial learning-state measure $\mu_0$ on $S \to Y$, projecting the
full state-event trajectory $(X_n, S_n, Y_n, Z_n)_{n \in \mathbb{N}}$ of `suppesRandomSystem` along
`aggregatedPath suppesProj` yields the exact state-event path law of `suppesReducedRandomSystem`. -/
theorem suppes_stateEventChainLaw_map_suppesProj
    (μ₀ : Measure (S → Y)) [IsFiniteMeasure μ₀]
    (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] :
    ((suppesRandomSystem lam pi).stateEventChainLaw μ₀).map (aggregatedPath suppesProj) =
      (suppesReducedRandomSystem lam pi).stateEventChainLaw μ₀ := by
  have hpath : aggregatedPath (suppesProj (S := S) (Y := Y)) = fun ω n ↦ suppesProj (ω n) :=
    funext fun ω ↦ aggregatedPath_def suppesProj ω
  rw [hpath, RandomSystemCompleteConnection.stateEventChainLaw_def,
    RandomSystemCompleteConnection.stateEventChainLaw_def]
  have h2 : (suppesRandomSystem lam pi).kernel = suppesEventKernel lam pi := rfl
  have h3 : (suppesReducedRandomSystem lam pi).kernel = suppesReducedEventKernel lam pi := rfl
  rw [h2, h3, ← compProd_suppesEventKernel_map_suppesProj μ₀ lam pi]
  exact Measure.markovChainLaw_map_comp (μ₀ ⊗ₘ suppesEventKernel lam pi)
    (suppesRandomSystem lam pi).stateEventKernel
    (suppesReducedRandomSystem lam pi).stateEventKernel
    measurable_suppesProj (suppesFullKernel_map_suppesProj lam pi)

/-- Under the Suppes random-system path law, the deterministic learning state update
$X_{n+1} = \mathrm{suppesUpdate}(X_n, E_n)$ holds almost surely on every trial (`main.tex:175`). -/
theorem suppes_stateEventChainLaw_ae_update [_root_.MeasurableEq Y]
    (μ₀ : Measure (S → Y)) [IsFiniteMeasure μ₀] (lam : S → Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] (n : ℕ) :
    ∀ᵐ ω ∂((suppesRandomSystem lam pi).stateEventChainLaw μ₀),
      (ω (n + 1)).1 = suppesUpdate (ω n).1 (ω n).2 := by
  let _ : _root_.MeasurableEq (S → Y) := ⟨by
    have hdiag : Set.diagonal (S → Y) =
        ⋂ s : S, (fun p : (S → Y) × (S → Y) ↦ (p.1 s, p.2 s)) ⁻¹' Set.diagonal Y := by
      ext ⟨f, g⟩; simp [Set.diagonal, funext_iff]
    rw [hdiag]
    exact MeasurableSet.iInter fun s ↦ MeasurableEq.measurableSet_diagonal.preimage
      (((measurable_pi_apply s).comp measurable_fst).prodMk
        ((measurable_pi_apply s).comp measurable_snd))⟩
  exact (suppesRandomSystem lam pi).stateEventChainLaw_ae_update μ₀ n

/-- On every trial $n \in \mathbb{N}$, the marginal distribution of the sampled stimulus pattern
$S_n$ under `(suppesRandomSystem lam pi).stateEventChainLaw μ₀` is `uniformStimulusMeasure S`. -/
theorem suppes_stateEventChainLaw_stimulus_law
    (μ₀ : Measure (S → Y)) [IsProbabilityMeasure μ₀] (lam : S → Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] (n : ℕ) :
    ((suppesRandomSystem lam pi).stateEventChainLaw μ₀).map (fun ω ↦ (ω n).2.1) =
      uniformStimulusMeasure S := by
  have hmeas_fst : Measurable (fun p : (S → Y) × (S × Y × Y) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hlaw : ((suppesRandomSystem lam pi).stateEventChainLaw μ₀).map (fun ω ↦ (ω n).2.1) =
      (aggregatedChainLaw (μ₀ ⊗ₘ suppesEventKernel lam pi)
        (suppesRandomSystem lam pi).stateEventKernel
        (fun p : (S → Y) × (S × Y × Y) ↦ p.2.1)).map (fun y ↦ y n) := by
    have hk : (suppesRandomSystem lam pi).kernel = suppesEventKernel lam pi := rfl
    rw [aggregatedChainLaw_def, RandomSystemCompleteConnection.stateEventChainLaw_def,
      hk, Measure.map_map (measurable_pi_apply n) (measurable_aggregatedPath hmeas_fst)]
    have hcomp : ((fun y : ℕ → S ↦ y n) ∘
        aggregatedPath fun p : (S → Y) × (S × Y × Y) ↦ p.2.1) = fun ω ↦ (ω n).2.1 := by
      funext ω; rw [Function.comp_apply, aggregatedPath_apply]
    rw [hcomp]
  rw [hlaw, aggregatedChainLaw_map_eval _ _ hmeas_fst n]
  cases n with
  | zero =>
    rw [pow_zero]
    have hbind :
        (μ₀ ⊗ₘ suppesEventKernel lam pi).bind
            ⇑(1 : Kernel ((S → Y) × (S × Y × Y)) ((S → Y) × (S × Y × Y))) =
          μ₀ ⊗ₘ suppesEventKernel lam pi := by
      ext A hA
      rw [Measure.bind_apply hA
        (1 : Kernel ((S → Y) × (S × Y × Y)) ((S → Y) × (S × Y × Y))).measurable.aemeasurable]
      have hfun : (fun a ↦ ((1 : Kernel ((S → Y) × (S × Y × Y)) ((S → Y) × (S × Y × Y))) a) A) =
          A.indicator 1 :=
        funext fun a ↦ by
          change (Kernel.id a) A = A.indicator 1 a
          rw [Kernel.id_apply, Measure.dirac_apply' a hA]
      rw [hfun, lintegral_indicator_one hA]
    rw [hbind, show (fun p : (S → Y) × (S × Y × Y) ↦ p.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd]
    change ((μ₀ ⊗ₘ suppesEventKernel lam pi).snd).map Prod.fst = uniformStimulusMeasure S
    rw [Measure.snd_compProd, Measure.map_bind (suppesEventKernel lam pi).measurable.aemeasurable
      measurable_fst.aemeasurable]
    simp_rw [suppesEventKernel_map_fst]
    rw [Measure.bind_const, measure_univ, one_smul]
  | succ k =>
    let K := (suppesRandomSystem lam pi).stateEventKernel
    rw [pow_succ']
    have hmul : ⇑(K * K ^ k) = fun p ↦ ((K ^ k) p).bind ⇑K := by
      ext1 p; exact Kernel.comp_apply _ _ p
    have hmeas_bind : AEMeasurable ⇑K ((μ₀ ⊗ₘ suppesEventKernel lam pi).bind ⇑(K ^ k)) :=
      K.measurable.aemeasurable
    rw [hmul, ← Measure.bind_bind (K ^ k).measurable.aemeasurable hmeas_bind,
      Measure.map_bind K.measurable.aemeasurable hmeas_fst.aemeasurable]
    have hstep : ∀ p, (K p).map (fun q ↦ q.2.1) = uniformStimulusMeasure S := fun p ↦ by
      rw [show (fun q : (S → Y) × (S × Y × Y) ↦ q.2.1) = Prod.fst ∘ Prod.snd from rfl,
        ← Measure.map_map measurable_fst measurable_snd,
        RandomSystemCompleteConnection.stateEventKernel_map_snd]
      exact suppesEventKernel_map_fst lam pi ((suppesRandomSystem lam pi).update p.1 p.2)
    simp_rw [hstep]
    rw [Measure.bind_const, measure_univ, one_smul]

/-- Conditional on the pre-event history up to trial $n$, the probability of sampling stimulus
pattern $s \in S$ on trial $n$ equals $1/|S|$ almost surely (`main.tex:171`). -/
theorem suppes_stateEventChainLaw_condExp_stimulus
    (μ₀ : Measure (S → Y)) [IsFiniteMeasure μ₀] (lam : S → Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] (n : ℕ) (s : S) :
    ((suppesRandomSystem lam pi).stateEventChainLaw μ₀)[
        ((fun ω : ℕ → (S → Y) × (S × Y × Y) ↦ (ω n).2.1) ⁻¹' {s}).indicator
          (fun _ ↦ (1 : ℝ)) |
        RandomSystemCompleteConnection.stateEventFiltration (S → Y) (S × Y × Y) n] =ᵐ[
      (suppesRandomSystem lam pi).stateEventChainLaw μ₀]
      fun _ ↦ (Fintype.card S : ℝ)⁻¹ := by
  have hA : MeasurableSet ({e : S × Y × Y | e.1 = s}) :=
    (measurableSet_singleton s).preimage measurable_fst
  have hce := (suppesRandomSystem lam pi).stateEventChainLaw_condExp_event μ₀ n hA
  change ((suppesRandomSystem lam pi).stateEventChainLaw μ₀)[
      ((fun ω : ℕ → (S → Y) × (S × Y × Y) ↦ (ω n).2) ⁻¹' {e | e.1 = s}).indicator
        (fun _ ↦ (1 : ℝ)) |
      RandomSystemCompleteConnection.stateEventFiltration (S → Y) (S × Y × Y) n] =ᵐ[_] _
  refine hce.mono fun ω hω ↦ ?_
  rw [hω]
  have hk : (suppesRandomSystem lam pi).kernel = suppesEventKernel lam pi := rfl
  rw [hk]
  change ((suppesEventKernel lam pi (ω n).1) (Prod.fst ⁻¹' {s})).toReal = (Fintype.card S : ℝ)⁻¹
  rw [← Measure.map_apply measurable_fst (measurableSet_singleton s),
    suppesEventKernel_map_fst, uniformStimulusMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

variable [MeasurableSingletonClass Y]

/-- **Conditional-probability equality chain for the Suppes model (`main.tex:155, 185-187`).** For
any state-event tuple $p = (x, s, y, z)$ with positive probability at trial $n$ and any measurable
event $B \subseteq (S \to Y) \times (S \times Y)$, conditioning on $\{(X_n, S_n, Y_n, Z_n) = p\}$
gives the same conditional probability for $\{(X_{n+1}, S_{n+1}, Z_{n+1}) \in B\}$ as conditioning
on $\{(X_n, S_n, Z_n) = (x, s, z)\}$ or its fiber $\mathrm{suppesProj}^{-1}(\{(x, s, z)\})$. -/
theorem suppes_reduced_cond_eq_chain
    (ν : Measure ((S → Y) × (S × Y × Y))) [IsFiniteMeasure ν]
    (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi]
    (n : ℕ) (p : (S → Y) × (S × Y × Y)) {B : Set ((S → Y) × (S × Y))} (hB : MeasurableSet B)
    (hp : markovChainLaw ν (suppesFullKernel lam pi) {ω | ω n = p} ≠ 0) :
    ((markovChainLaw ν (suppesFullKernel lam pi))[|{ω | ω n = p}])
        {ω | suppesProj (ω (n + 1)) ∈ B} =
      ((markovChainLaw ν (suppesFullKernel lam pi))[|{ω | suppesProj (ω n) = suppesProj p}])
        {ω | suppesProj (ω (n + 1)) ∈ B} ∧
    ((markovChainLaw ν (suppesFullKernel lam pi))[|{ω | suppesProj (ω n) = suppesProj p}])
        {ω | suppesProj (ω (n + 1)) ∈ B} =
      ((markovChainLaw ν (suppesFullKernel lam pi))[|
          {ω | ω n ∈ suppesProj ⁻¹' {suppesProj p}}])
        {ω | suppesProj (ω (n + 1)) ∈ B} :=
  burke_rosenblatt_cond_eq_chain ν (suppesFullKernel lam pi) measurable_suppesProj
    (isBurkeRosenblattLumpable_suppesFullKernel lam pi) n p hB hp

variable [Countable Y] [Nonempty Y]

/-- On a discrete countable location space $Y$, the canonical Burke–Rosenblatt `lumpedKernel` of
`suppesFullKernel lam pi` along `suppesProj` coincides with the state-event transition kernel
`(suppesReducedRandomSystem lam pi).stateEventKernel` of the reduced Suppes random system. -/
theorem lumpedKernel_suppesFullKernel (lam : S → Kernel Y Y)
    [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] :
    lumpedKernel (suppesFullKernel lam pi) suppesProj measurable_suppesProj =
      (suppesReducedRandomSystem lam pi).stateEventKernel := by
  ext q : 1
  obtain ⟨p, rfl⟩ := surjective_suppesProj q
  rw [← map_eq_lumpedKernel_of_isBurkeRosenblattLumpable measurable_suppesProj
    (isBurkeRosenblattLumpable_suppesFullKernel lam pi) p, suppesFullKernel_map_suppesProj]

/-- **Main Application of Burke–Rosenblatt Lumpability to the Suppes Pattern Model (path-law
form, `main.tex:187`).** For any finite initial distribution $\nu$ on the full state-event space
$(S \to Y) \times (S \times Y \times Y)$, the aggregated process
$Y_n = \mathrm{suppesProj}(X_n, S_n, Y_n, Z_n) = (X_n, S_n, Z_n)$ has the Markov chain path law
with initial distribution $\nu.\mathrm{map}\ \mathrm{suppesProj}$ and transition kernel
`lumpedKernel (suppesFullKernel lam pi) suppesProj measurable_suppesProj`. -/
theorem suppes_reduced_aggregated_markov
    (ν : Measure ((S → Y) × (S × Y × Y))) [IsFiniteMeasure ν]
    (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] :
    aggregatedChainLaw ν (suppesFullKernel lam pi) suppesProj =
      markovChainLaw (ν.map suppesProj)
        (lumpedKernel (suppesFullKernel lam pi) suppesProj measurable_suppesProj) :=
  burke_rosenblatt_aggregated_markov ν (suppesFullKernel lam pi) measurable_suppesProj
    (isBurkeRosenblattLumpable_suppesFullKernel lam pi)

/-- **Main Application of Burke–Rosenblatt Lumpability to the Suppes Pattern Model (filtered
process form, `main.tex:187`).** Under `markovChainLaw ν (suppesFullKernel lam pi)`, the reduced
coordinate process $n \mapsto \mathrm{suppesProj}(\omega(n)) = (X_n(\omega), S_n(\omega),
Z_n(\omega))$ is a homogeneous Markov chain relative to its natural aggregated history filtration
`aggregatedFiltration suppesProj measurable_suppesProj`. -/
theorem isMarkovChain_suppes_reduced
    (ν : Measure ((S → Y) × (S × Y × Y))) [IsFiniteMeasure ν]
    (lam : S → Kernel Y Y) [∀ s, IsMarkovKernel (lam s)] (pi : Kernel Y Y) [IsMarkovKernel pi] :
    IsMarkovChain (aggregatedFiltration suppesProj measurable_suppesProj)
      (fun n (ω : ℕ → (S → Y) × (S × Y × Y)) ↦ suppesProj (ω n))
      (lumpedKernel (suppesFullKernel lam pi) suppesProj measurable_suppesProj)
      (markovChainLaw ν (suppesFullKernel lam pi)) :=
  isMarkovChain_aggregated_of_burke_rosenblatt ν (suppesFullKernel lam pi) measurable_suppesProj
    (isBurkeRosenblattLumpable_suppesFullKernel lam pi)

private theorem markovChainLaw_congr {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (κ₁ κ₂ : Kernel α α) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) :
    markovChainLaw μ κ₁ = markovChainLaw μ κ₂ := by
  subst h; rfl

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Concrete response kernel family $\lambda : \mathrm{Fin}\ 2 \to \mathrm{Kernel}\ (\mathrm{Fin}\
3)\ (\mathrm{Fin}\ 3)$ on 2 stimulus patterns and 3 rim locations for non-vacuity verification: on
pattern $0$ the subject predicts $x_0$, and on pattern $1$ the subject shifts prediction by
$+1 \pmod 3$. -/
def suppesBenchmarkLam : Fin 2 → Kernel (Fin 3) (Fin 3)
  | 0 => Kernel.id
  | 1 => Kernel.deterministic (fun y ↦ y + 1) (measurable_of_countable _)

instance (s : Fin 2) : IsMarkovKernel (suppesBenchmarkLam s) := by
  fin_cases s <;> dsimp [suppesBenchmarkLam] <;> infer_instance

/-- Concrete illumination kernel $\pi : \mathrm{Kernel}\ (\mathrm{Fin}\ 3)\ (\mathrm{Fin}\ 3)$
shifting the subject's prediction by $+1 \pmod 3$. -/
def suppesBenchmarkPi : Kernel (Fin 3) (Fin 3) :=
  Kernel.deterministic (fun y ↦ y + 1) (measurable_of_countable _)

instance : IsMarkovKernel suppesBenchmarkPi := by rw [suppesBenchmarkPi]; infer_instance

/-- Concrete non-vacuity verification for the Suppes pattern learning model on $N = 2$ stimulus
patterns (`Fin 2`) and $3$ discrete rim locations (`Fin 3`):
1. Uniform stimulus sampling assigns probability $1/2$ to each stimulus pattern.
2. `suppesProj` is genuinely many-to-one (`¬ Function.Injective suppesProj`).
3. `suppesUpdate` genuinely modifies the learning state on the sampled stimulus pattern while
   preserving unsampled patterns and ignoring the subject's prediction $y$.
4. The full state-event kernel `suppesFullKernel` satisfies Burke–Rosenblatt lumpability with
   respect to `suppesProj`, and the reduced process $(X_n, S_n, Z_n)$ is a Markov chain under
   `suppes_reduced_aggregated_markov` and `isMarkovChain_suppes_reduced`. -/
theorem suppes_nonvacuity_benchmark :
    uniformStimulusMeasure (Fin 2) {(0 : Fin 2)} = (2 : ℝ≥0∞)⁻¹ ∧
      ¬ Function.Injective (suppesProj (S := Fin 2) (Y := Fin 3)) ∧
      suppesUpdate (fun _ : Fin 2 ↦ (0 : Fin 3)) ((0, 1, 2) : Fin 2 × Fin 3 × Fin 3) ≠
        (fun _ : Fin 2 ↦ (0 : Fin 3)) ∧
      IsBurkeRosenblattLumpable
        (suppesFullKernel suppesBenchmarkLam suppesBenchmarkPi)
        (suppesProj (S := Fin 2) (Y := Fin 3)) ∧
      (∀ ν : Measure ((Fin 2 → Fin 3) × (Fin 2 × Fin 3 × Fin 3)), [IsFiniteMeasure ν] →
        aggregatedChainLaw ν (suppesFullKernel suppesBenchmarkLam suppesBenchmarkPi) suppesProj =
          markovChainLaw (ν.map suppesProj)
            (suppesReducedRandomSystem suppesBenchmarkLam suppesBenchmarkPi).stateEventKernel ∧
        IsMarkovChain (aggregatedFiltration suppesProj measurable_suppesProj)
          (fun n ω ↦ suppesProj (ω n))
          (lumpedKernel (suppesFullKernel suppesBenchmarkLam suppesBenchmarkPi)
            suppesProj measurable_suppesProj)
          (markovChainLaw ν (suppesFullKernel suppesBenchmarkLam suppesBenchmarkPi))) := by
  refine ⟨?_, ?_, ?_, isBurkeRosenblattLumpable_suppesFullKernel _ _, fun ν _ ↦ ⟨?_, ?_⟩⟩
  · rw [uniformStimulusMeasure_singleton]; norm_num
  · intro hinj
    have h0 := hinj (show suppesProj ((fun _ : Fin 2 ↦ (0 : Fin 3)), (0, 0, 0)) =
      suppesProj ((fun _ : Fin 2 ↦ (0 : Fin 3)), (0, 1, 0)) by simp [suppesProj_apply])
    simp at h0
  · intro h
    have h0 := congrFun h (0 : Fin 2)
    simp at h0
  · rw [suppes_reduced_aggregated_markov]
    exact markovChainLaw_congr _ _ _ (lumpedKernel_suppesFullKernel _ _)
  · exact isMarkovChain_suppes_reduced ν suppesBenchmarkLam suppesBenchmarkPi

end Papers.arxiv_2311_01476
