module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulo Queiroz, João P. Vilela, Edmundo
   Monteiro, "Computation-Limited Signals: A Channel Capacity Regime Constrained by
   Computational Complexity", arXiv:2310.05794 (v3), https://arxiv.org/abs/2310.05794v3, DOI:
   https://doi.org/10.1109/LCOMM.2024.3417711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05794.Asymptotics

/-!
# Spectro-Computational Throughput, Efficiency, and Rate Bridges

This module formalizes Section III ("Fundamentals of Spectro-Computational Complexity") and the
Section II–III rate/asymptotic bridges of Queiroz, Vilela, and Monteiro, *Computation-Limited
Signals: A Channel Capacity Regime Constrained by Computational Complexity* (`arXiv:2310.05794v3`).

We define the baseband signal processing runtime $T_{\mathrm{comp}}(W) = T(W)/\mathcal{I}$, the
algorithmic throughput $A(W) = B(W)/T_{\mathrm{comp}}(W)$, the spectro-computational (SC)
throughput $SC_R(W) = B(W)/(T_{\mathrm{comp}}(W) + T_{\mathrm{sym}})$ (both for constant symbol
duration $T_{\mathrm{sym}}$ and for bounded function $T_{\mathrm{sym}}(W)$), the
hardware-normalized SC throughput $B(W)/T(W)$ ($\mathcal{I} = 1, T_{\mathrm{sym}} = 0$), and the SC
efficiency $SC_{SE}(W) = SC_R(W)/W$. We then prove the strict rate hierarchy $SC_R < R < C$
(Fig. 1), the coincidence $R_{\mathrm{comp}}$ (with $t = \mathcal{I}^{-1}$) $= SC_R$, and the
asymptotic interchangeability $SC_R(W) \sim A(W) = \Theta(B(W)/T(W))$ as $T(W) \to \infty$.

## Main declarations

* `Papers.arxiv_2310_05794.compTime`: Baseband runtime $T_{\mathrm{comp}}(W) = T(W)/\mathcal{I}$.
* `Papers.arxiv_2310_05794.algThroughput`: Algorithmic throughput
  $A(W) = B(W)/T_{\mathrm{comp}}(W) = \mathcal{I} B(W)/T(W)$.
* `Papers.arxiv_2310_05794.scThroughput`, `Papers.arxiv_2310_05794.scThroughputFun`:
  Spectro-computational throughput $SC_R(W) = B(W)/(T_{\mathrm{comp}}(W) + T_{\mathrm{sym}})$ for
  constant and general $T_{\mathrm{sym}}$.
* `Papers.arxiv_2310_05794.normScThroughput`: Normalized SC throughput $B(W)/T(W)$.
* `Papers.arxiv_2310_05794.scEfficiency`: SC efficiency $SC_{SE}(W) = SC_R(W)/W$.
* `Papers.arxiv_2310_05794.eq_sc_normalized`: Coincidence $A(W) = SC_R(W) = B(W)/T(W)$ at
  $\mathcal{I} = 1, T_{\mathrm{sym}} = 0$.
* `Papers.arxiv_2310_05794.scThroughput_lt_classicDataRate_lt_awgnCapacity`: Strict capacity
  hierarchy $SC_R(W) < R(W) < C(W, \mathsf{SNR})$ under positive runtime overhead.
* `Papers.arxiv_2310_05794.isEquivalent_scThroughputFun_algThroughput`,
  `Papers.arxiv_2310_05794.isLimitTheta_scThroughputFun_normScThroughput`: Asymptotic
  interchangeability of $SC_R(W)$, $A(W)$, and $B(W)/T(W)$.

## Source correspondence

* `\label{subsec:scanalysis}` (Section III) and `\label{fig:generalsc}` (Fig. 1):
  `Papers.arxiv_2310_05794.compTime`, `Papers.arxiv_2310_05794.algThroughput`,
  `Papers.arxiv_2310_05794.scThroughput`,
  `Papers.arxiv_2310_05794.scThroughput_lt_classicDataRate_lt_awgnCapacity`.
* `\eqref{eq:tcomp}`: `Papers.arxiv_2310_05794.compTime`,
  `Papers.arxiv_2310_05794.compTime_def`.
* `\eqref{eq:algthroughput}`: `Papers.arxiv_2310_05794.algThroughput`,
  `Papers.arxiv_2310_05794.algThroughput_eq`,
  `Papers.arxiv_2310_05794.isLimitTheta_algThroughput_normScThroughput`.
* `\eqref{eq:sctime}`: `Papers.arxiv_2310_05794.scThroughput`,
  `Papers.arxiv_2310_05794.scThroughputFun`, `Papers.arxiv_2310_05794.scThroughput_eq`,
  `Papers.arxiv_2310_05794.scThroughput_zero_sym`,
  `Papers.arxiv_2310_05794.compTime_le_sym_iff`.
* `\eqref{eq:sc}`: `Papers.arxiv_2310_05794.normScThroughput`,
  `Papers.arxiv_2310_05794.eq_sc_normalized`,
  `Papers.arxiv_2310_05794.isEquivalent_scThroughputFun_algThroughput`,
  `Papers.arxiv_2310_05794.isLimitTheta_scThroughputFun_algThroughput`,
  `Papers.arxiv_2310_05794.isLimitTheta_scThroughputFun_normScThroughput`.
* `\eqref{eq:sce}`: `Papers.arxiv_2310_05794.scEfficiency`,
  `Papers.arxiv_2310_05794.scEfficiency_one_zero`,
  `Papers.arxiv_2310_05794.scEfficiency_lt_spectralEfficiency_classicDataRate`.
* `\eqref{eq:dataratecomp}` and `\eqref{eq:sctime}` bridge:
  `Papers.arxiv_2310_05794.compDataRate_inv_eq_scThroughput`,
  `Papers.arxiv_2310_05794.compDataRateFun_inv_eq_scThroughputFun`,
  `Papers.arxiv_2310_05794.tendsto_scThroughputFun_atTop_of_isLimitLittleOmega`,
  `Papers.arxiv_2310_05794.tendsto_scThroughputFun_zero_of_isLimitLittleO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05794

open Filter Asymptotics
open scoped Topology

/-! ### Section III: Fundamentals of Spectro-Computational Complexity -/

section Fundamentals

variable {α : Type*}

/-- The baseband signal processing runtime $T_{\mathrm{comp}}(W) = T(W) / \mathcal{I}$, where
$T(W)$ is the number of algorithmic instructions required to process a message at parameter $W$
and $\mathcal{I}$ is the processor instruction rate in instructions per unit time. -/
noncomputable def compTime (T : α → ℝ) (I : ℝ) (W : α) : ℝ :=
  T W / I

/-- Definitional unfolding of `compTime`. -/
@[grind =]
theorem compTime_def (T : α → ℝ) (I : ℝ) (W : α) :
    compTime T I W = T W / I := by
  rfl

/-- At unit instruction rate $\mathcal{I} = 1$, the computational runtime equals the instruction
count $T(W)$. -/
@[simp, grind =]
theorem compTime_one (T : α → ℝ) (W : α) :
    compTime T 1 W = T W := by
  rw [compTime_def, div_one]

/-- The computational runtime is strictly positive whenever the instruction count $T(W)$ and the
processor instruction rate $\mathcal{I}$ are strictly positive. -/
theorem compTime_pos {T : α → ℝ} {I : ℝ} {W : α} (hT : 0 < T W) (hI : 0 < I) :
    0 < compTime T I W := by
  rw [compTime_def]
  exact div_pos hT hI

/-- The computational runtime is nonnegative whenever the instruction count $T(W)$ and the
processor instruction rate $\mathcal{I}$ are nonnegative. -/
theorem compTime_nonneg {T : α → ℝ} {I : ℝ} {W : α} (hT : 0 ≤ T W) (hI : 0 ≤ I) :
    0 ≤ compTime T I W := by
  rw [compTime_def]
  exact div_nonneg hT hI

/-- For positive instruction rate $\mathcal{I} > 0$ and positive symbol duration
$T_{\mathrm{sym}} > 0$, the real-time constraint that computation time not exceed the symbol
duration ($T(W)/\mathcal{I} \le T_{\mathrm{sym}}$, avoiding inter-symbol idle periods) is
equivalent to $T(W)/T_{\mathrm{sym}} \le \mathcal{I}$. -/
theorem compTime_le_sym_iff {T : α → ℝ} {I T_sym : ℝ} {W : α}
    (hI : 0 < I) (hTsym : 0 < T_sym) :
    compTime T I W ≤ T_sym ↔ T W / T_sym ≤ I := by
  rw [compTime_def, div_le_iff₀ hI, div_le_iff₀ hTsym, mul_comm]

/-- The algorithmic throughput $A(W) = B(W) / T_{\mathrm{comp}}(W)$ of a baseband processor
turning a $B(W)$-bit message into a baseband signal in runtime $T_{\mathrm{comp}}(W)$. -/
noncomputable def algThroughput (B T : α → ℝ) (I : ℝ) (W : α) : ℝ :=
  B W / compTime T I W

/-- Definitional unfolding of `algThroughput`. -/
@[grind =]
theorem algThroughput_def (B T : α → ℝ) (I : ℝ) (W : α) :
    algThroughput B T I W = B W / compTime T I W := by
  rfl

/-- Algebraic reorganization of the algorithmic throughput as
$A(W) = \mathcal{I} B(W) / T(W)$. -/
theorem algThroughput_eq (B T : α → ℝ) (I : ℝ) (W : α) :
    algThroughput B T I W = I * B W / T W := by
  rw [algThroughput_def, compTime_def, div_div_eq_mul_div, mul_comm]

/-- The algorithmic throughput is strictly positive whenever the message bit count $B(W)$, the
instruction count $T(W)$, and the processor instruction rate $\mathcal{I}$ are strictly
positive. -/
theorem algThroughput_pos {B T : α → ℝ} {I : ℝ} {W : α}
    (hB : 0 < B W) (hT : 0 < T W) (hI : 0 < I) :
    0 < algThroughput B T I W := by
  rw [algThroughput_def]
  exact div_pos hB (compTime_pos hT hI)

/-- The spectro-computational (SC) throughput
$SC_R(W) = B(W) / (T_{\mathrm{comp}}(W) + T_{\mathrm{sym}})$, accounting for both baseband
processing runtime $T_{\mathrm{comp}}(W)$ and constant symbol duration $T_{\mathrm{sym}}$. -/
noncomputable def scThroughput (B T : α → ℝ) (I T_sym : ℝ) (W : α) : ℝ :=
  B W / (compTime T I W + T_sym)

/-- Definitional unfolding of `scThroughput`. -/
@[grind =]
theorem scThroughput_def (B T : α → ℝ) (I T_sym : ℝ) (W : α) :
    scThroughput B T I T_sym W = B W / (compTime T I W + T_sym) := by
  rfl

/-- Explicit formula for the spectro-computational throughput in terms of $T(W)/\mathcal{I}$
and $T_{\mathrm{sym}}$. -/
theorem scThroughput_eq (B T : α → ℝ) (I T_sym : ℝ) (W : α) :
    scThroughput B T I T_sym W = B W / (T W / I + T_sym) := by
  rw [scThroughput_def, compTime_def]

/-- General spectro-computational (SC) throughput
$SC_R(W) = B(W) / (T_{\mathrm{comp}}(W) + T_{\mathrm{sym}}(W))$ with possibly varying
symbol duration $T_{\mathrm{sym}}(W)$. -/
noncomputable def scThroughputFun (B T : α → ℝ) (I : ℝ) (T_sym : α → ℝ) (W : α) : ℝ :=
  B W / (compTime T I W + T_sym W)

/-- Definitional unfolding of `scThroughputFun`. -/
@[grind =]
theorem scThroughputFun_def (B T : α → ℝ) (I : ℝ) (T_sym : α → ℝ) (W : α) :
    scThroughputFun B T I T_sym W = B W / (compTime T I W + T_sym W) := by
  rfl

/-- Constant-symbol-period specialization relating `scThroughput` and `scThroughputFun`. -/
theorem scThroughput_eq_scThroughputFun (B T : α → ℝ) (I T_sym : ℝ) (W : α) :
    scThroughput B T I T_sym W = scThroughputFun B T I (fun _ ↦ T_sym) W := by
  rfl

/-- The spectro-computational throughput is strictly positive when the message bit count $B(W)$ is
positive, the instruction count $T(W)$ is nonnegative, and the processor rate $\mathcal{I}$ and
symbol duration $T_{\mathrm{sym}}$ are positive. -/
theorem scThroughput_pos {B T : α → ℝ} {I T_sym : ℝ} {W : α}
    (hB : 0 < B W) (hT : 0 ≤ T W) (hI : 0 < I) (hTsym : 0 < T_sym) :
    0 < scThroughput B T I T_sym W := by
  rw [scThroughput_def]
  exact div_pos hB (add_pos_of_nonneg_of_pos (compTime_nonneg hT hI.le) hTsym)

/-- When the symbol duration $T_{\mathrm{sym}}$ is set to $0$, the spectro-computational
throughput reduces to the algorithmic throughput $A(W)$. -/
@[simp, grind =]
theorem scThroughput_zero_sym (B T : α → ℝ) (I : ℝ) (W : α) :
    scThroughput B T I 0 W = algThroughput B T I W := by
  rw [scThroughput_def, add_zero, algThroughput_def]

/-- The hardware-normalized spectro-computational throughput $B(W)/T(W)$ in bits per
instruction, corresponding to $\mathcal{I} = 1$ and $T_{\mathrm{sym}} = 0$. -/
noncomputable def normScThroughput (B T : α → ℝ) (W : α) : ℝ :=
  B W / T W

/-- Definitional unfolding of `normScThroughput`. -/
@[grind =]
theorem normScThroughput_def (B T : α → ℝ) (W : α) :
    normScThroughput B T W = B W / T W := by
  rfl

/-- At unit processor rate $\mathcal{I} = 1$, the algorithmic throughput reduces to the
hardware-normalized ratio $B(W)/T(W)$. -/
@[simp, grind =]
theorem algThroughput_one (B T : α → ℝ) (W : α) :
    algThroughput B T 1 W = normScThroughput B T W := by
  rw [algThroughput_def, compTime_one, normScThroughput_def]

/-- At unit processor rate $\mathcal{I} = 1$ and zero symbol duration $T_{\mathrm{sym}} = 0$, the
spectro-computational throughput equals the hardware-normalized ratio $B(W)/T(W)$. -/
theorem scThroughput_one_zero (B T : α → ℝ) (W : α) :
    scThroughput B T 1 0 W = normScThroughput B T W := by
  rw [scThroughput_zero_sym, algThroughput_one]

/-- When $\mathcal{I} = 1$ and $T_{\mathrm{sym}} = 0$, the algorithmic throughput and the
spectro-computational throughput coincide and equal $B(W)/T(W)$. -/
theorem eq_sc_normalized (B T : α → ℝ) (W : α) :
    algThroughput B T 1 W = scThroughput B T 1 0 W ∧
      scThroughput B T 1 0 W = B W / T W :=
  ⟨(scThroughput_zero_sym B T 1 W).symm, scThroughput_one_zero B T W⟩

/-- For nonnegative message bit count $B(W) \ge 0$, positive runtime $T(W)/\mathcal{I} > 0$,
and nonnegative symbol duration $T_{\mathrm{sym}}(W) \ge 0$, `scThroughputFun` is bounded above
by `algThroughput`. -/
theorem scThroughputFun_le_algThroughput {B T : α → ℝ} {I : ℝ} {T_sym : α → ℝ} {W : α}
    (hB : 0 ≤ B W) (hT : 0 < T W) (hI : 0 < I) (hTsym : 0 ≤ T_sym W) :
    scThroughputFun B T I T_sym W ≤ algThroughput B T I W := by
  rw [scThroughputFun_def, algThroughput_def]
  exact div_le_div_of_nonneg_left hB (compTime_pos hT hI) (le_add_of_nonneg_right hTsym)

/-- For nonnegative message bit count $B(W) \ge 0$, positive runtime $T(W)/\mathcal{I} > 0$,
and nonnegative symbol duration $T_{\mathrm{sym}} \ge 0$, `scThroughput` is bounded above by
`algThroughput`. -/
theorem scThroughput_le_algThroughput {B T : α → ℝ} {I T_sym : ℝ} {W : α}
    (hB : 0 ≤ B W) (hT : 0 < T W) (hI : 0 < I) (hTsym : 0 ≤ T_sym) :
    scThroughput B T I T_sym W ≤ algThroughput B T I W := by
  rw [scThroughput_eq_scThroughputFun]
  exact scThroughputFun_le_algThroughput hB hT hI hTsym

/-- Whenever $B(W) > 0$, $T(W) > 0$, $\mathcal{I} > 0$, and $T_{\mathrm{sym}} > 0$,
the spectro-computational throughput $SC_R(W)$ is strictly smaller than the classic channel
data rate $B(W)/T_{\mathrm{sym}}$. -/
theorem scThroughput_lt_div_sym {B T : α → ℝ} {I T_sym : ℝ} {W : α}
    (hB : 0 < B W) (hT : 0 < T W) (hI : 0 < I) (hTsym : 0 < T_sym) :
    scThroughput B T I T_sym W < B W / T_sym := by
  rw [scThroughput_def]
  exact div_lt_div_of_pos_left hB hTsym (lt_add_of_pos_left T_sym (compTime_pos hT hI))

/-- The spectro-computational efficiency $SC_{SE}(W) = SC_R(W)/W$ in bits per unit time per
Hertz. -/
noncomputable def scEfficiency (B T : ℝ → ℝ) (I T_sym W : ℝ) : ℝ :=
  scThroughput B T I T_sym W / W

/-- Definitional unfolding of `scEfficiency`. -/
@[grind =]
theorem scEfficiency_def (B T : ℝ → ℝ) (I T_sym W : ℝ) :
    scEfficiency B T I T_sym W = scThroughput B T I T_sym W / W := by
  rfl

/-- Under the hardware-normalized condition $\mathcal{I} = 1$ and $T_{\mathrm{sym}} = 0$, the
spectro-computational efficiency equals $(B(W)/T(W))/W$ in bits per instruction per Hertz. -/
@[simp, grind =]
theorem scEfficiency_one_zero (B T : ℝ → ℝ) (W : ℝ) :
    scEfficiency B T 1 0 W = normScThroughput B T W / W := by
  rw [scEfficiency_def, scThroughput_one_zero]

end Fundamentals

/-! ### Section II–III Bridges and Asymptotic Interchangeability -/

section Bridges

variable {α : Type*} {l : Filter α}

/-- The complexity-constrained data rate $R_{\mathrm{comp}}(W)$ at per-instruction runtime
$t = \mathcal{I}^{-1}$ coincides with the spectro-computational throughput $SC_R(W)$ at
instruction rate $\mathcal{I}$. -/
theorem compDataRateFun_inv_eq_scThroughputFun (B T : ℝ → ℝ) (I : ℝ) (T_sym : ℝ → ℝ) (W : ℝ) :
    compDataRateFun B T I⁻¹ T_sym W = scThroughputFun B T I T_sym W := by
  rw [compDataRateFun_def, scThroughputFun_def, compTime_def, inv_mul_eq_div]

/-- Constant-symbol-period coincidence of $R_{\mathrm{comp}}(W)$ at $t = \mathcal{I}^{-1}$ and
$SC_R(W)$ at instruction rate $\mathcal{I}$. -/
theorem compDataRate_inv_eq_scThroughput (B T : ℝ → ℝ) (I T_sym W : ℝ) :
    compDataRate B T I⁻¹ T_sym W = scThroughput B T I T_sym W := by
  rw [compDataRate_eq_compDataRateFun, scThroughput_eq_scThroughputFun]
  exact compDataRateFun_inv_eq_scThroughputFun B T I (fun _ ↦ T_sym) W

/-- Symmetry of the bridge between `scThroughput` and `compDataRate`. -/
theorem scThroughput_eq_compDataRate_inv (B T : ℝ → ℝ) (I T_sym W : ℝ) :
    scThroughput B T I T_sym W = compDataRate B T I⁻¹ T_sym W :=
  (compDataRate_inv_eq_scThroughput B T I T_sym W).symm

/-- When $B(W) > 0$, $T(W) > 0$, $\mathcal{I} > 0$, and $T_{\mathrm{sym}} > 0$, the
spectro-computational throughput $SC_R(W)$ is strictly smaller than the classic symbol data rate
$R(W) = B(W)/T_{\mathrm{sym}}$. -/
theorem scThroughput_lt_classicDataRate {B T : ℝ → ℝ} {I T_sym W : ℝ}
    (hB : 0 < B W) (hT : 0 < T W) (hI : 0 < I) (hTsym : 0 < T_sym) :
    scThroughput B T I T_sym W < classicDataRate B T_sym W := by
  rw [classicDataRate_def]
  exact scThroughput_lt_div_sym hB hT hI hTsym

/-- Full strict rate hierarchy of the system model: under positive overhead ($B(W) > 0$,
$T(W) > 0$, $\mathcal{I} > 0$, $T_{\mathrm{sym}} > 0$) and Shannon-feasible classic rate
($R(W) < C(W, \mathsf{SNR})$), we have $SC_R(W) < R(W) < C(W, \mathsf{SNR})$. -/
theorem scThroughput_lt_classicDataRate_lt_awgnCapacity {B T : ℝ → ℝ} {I T_sym W snr : ℝ}
    (hB : 0 < B W) (hT : 0 < T W) (hI : 0 < I) (hTsym : 0 < T_sym)
    (hR : classicDataRate B T_sym W < awgnCapacity W snr) :
    scThroughput B T I T_sym W < classicDataRate B T_sym W ∧
      classicDataRate B T_sym W < awgnCapacity W snr :=
  ⟨scThroughput_lt_classicDataRate hB hT hI hTsym, hR⟩

/-- Under positive overhead and positive bandwidth $W > 0$, the spectro-computational efficiency
$SC_{SE}(W)$ is strictly smaller than the classic spectral efficiency $SE = R(W)/W$. -/
theorem scEfficiency_lt_spectralEfficiency_classicDataRate {B T : ℝ → ℝ} {I T_sym W : ℝ}
    (hB : 0 < B W) (hT : 0 < T W) (hI : 0 < I) (hTsym : 0 < T_sym) (hW : 0 < W) :
    scEfficiency B T I T_sym W < spectralEfficiency (classicDataRate B T_sym W) W := by
  rw [scEfficiency_def, spectralEfficiency_def]
  exact div_lt_div_of_pos_right (scThroughput_lt_classicDataRate hB hT hI hTsym) hW

/-- For fixed processor rate $\mathcal{I} > 0$, whenever $B(W)$ and $T(W)$ are eventually nonzero
along $l$, the algorithmic throughput satisfies $A(W) = \Theta(B(W)/T(W))$ with ratio limit
$\mathcal{I}$. -/
theorem isLimitTheta_algThroughput_normScThroughput {B T : α → ℝ} {I : ℝ} (hI : 0 < I)
    (hB : ∀ᶠ W in l, B W ≠ 0) (hT : ∀ᶠ W in l, T W ≠ 0) :
    IsLimitTheta l (fun W ↦ algThroughput B T I W) (normScThroughput B T) := by
  rw [isLimitTheta_iff]
  refine ⟨I, hI, ?_⟩
  have heq : (fun _ : α ↦ I) =ᶠ[l]
      fun W ↦ algThroughput B T I W / normScThroughput B T W := by
    refine (hB.and hT).mono fun W ⟨hBW, hTW⟩ ↦ ?_
    dsimp only
    rw [algThroughput_eq, normScThroughput_def, mul_div_assoc]
    have hdiv : B W / T W ≠ 0 := div_ne_zero hBW hTW
    exact (mul_div_cancel_right₀ I hdiv).symm
  exact tendsto_const_nhds.congr' heq

/-- For fixed processor rate $\mathcal{I} > 0$, $T(W) \to \infty$, $T_{\mathrm{sym}} = o(T)$,
and eventually nonzero $B(W)$, the SC throughput $SC_R(W)$ has the same asymptotic order of
growth as the hardware-normalized ratio $B(W)/T(W)$. -/
theorem isLimitTheta_scThroughputFun_normScThroughput {B T T_sym : ℝ → ℝ} {I : ℝ} (hI : 0 < I)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hB : ∀ᶠ W in Filter.atTop, B W ≠ 0) :
    IsLimitTheta Filter.atTop (fun W ↦ scThroughputFun B T I T_sym W)
      (normScThroughput B T) := by
  have hcomp := isLimitTheta_compDataRateFun_div (inv_pos.mpr hI) hT hTsym hB
  have h1 : (fun W ↦ compDataRateFun B T I⁻¹ T_sym W) =
      fun W ↦ scThroughputFun B T I T_sym W :=
    funext (compDataRateFun_inv_eq_scThroughputFun B T I T_sym)
  have h2 : (fun W ↦ B W / T W) = normScThroughput B T :=
    funext fun W ↦ (normScThroughput_def B T W).symm
  rwa [h1, h2] at hcomp

/-- Constant-$T_{\mathrm{sym}}$ specialization of `isLimitTheta_scThroughputFun_normScThroughput`.
-/
theorem isLimitTheta_scThroughput_normScThroughput {B T : ℝ → ℝ} {I : ℝ} (hI : 0 < I)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hB : ∀ᶠ W in Filter.atTop, B W ≠ 0) (T_sym : ℝ) :
    IsLimitTheta Filter.atTop (fun W ↦ scThroughput B T I T_sym W) (normScThroughput B T) := by
  have hcomp := isLimitTheta_compDataRate_div (inv_pos.mpr hI) hT hB T_sym
  have h1 : (fun W ↦ compDataRate B T I⁻¹ T_sym W) = fun W ↦ scThroughput B T I T_sym W :=
    funext (compDataRate_inv_eq_scThroughput B T I T_sym)
  have h2 : (fun W ↦ B W / T W) = normScThroughput B T :=
    funext fun W ↦ (normScThroughput_def B T W).symm
  rwa [h1, h2] at hcomp

/-- Asymptotic equivalence $SC_R(W) \sim A(W)$ as $W \to \infty$ when $\mathcal{I} > 0$,
$T(W) \to \infty$, $T_{\mathrm{sym}} = o(T)$, and $B(W)$ is eventually nonzero. -/
theorem isEquivalent_scThroughputFun_algThroughput {B T T_sym : ℝ → ℝ} {I : ℝ} (hI : 0 < I)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hB : ∀ᶠ W in Filter.atTop, B W ≠ 0) :
    (fun W ↦ scThroughputFun B T I T_sym W) ~[Filter.atTop]
      fun W ↦ algThroughput B T I W := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiv : Filter.Tendsto (fun W ↦ T_sym W / T W) Filter.atTop (nhds 0) :=
    hTsym.tendsto_div_nhds_zero
  have hden : Filter.Tendsto (fun W ↦ I⁻¹ + T_sym W / T W) Filter.atTop (nhds I⁻¹) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  have hlim : Filter.Tendsto (fun W ↦ I⁻¹ / (I⁻¹ + T_sym W / T W)) Filter.atTop (nhds 1) := by
    have hinv := hden.inv₀ (inv_ne_zero hI.ne')
    have hmul := (tendsto_const_nhds (x := I⁻¹)).mul hinv
    rw [mul_inv_cancel₀ (inv_ne_zero hI.ne')] at hmul
    exact hmul.congr fun W ↦ (div_eq_mul_inv _ _).symm
  have hTne : ∀ᶠ W in Filter.atTop, T W ≠ 0 := hT.eventually (eventually_ne_atTop 0)
  refine hlim.congr' ((hB.and hTne).mono fun W ⟨hBW, hTW⟩ ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [scThroughputFun_def, algThroughput_eq, compTime_def]
  have hIne : I ≠ 0 := hI.ne'
  field_simp

/-- Asymptotic interchangeability of SC throughput and algorithmic throughput:
$SC_R(W) = \Theta(A(W))$ as $W \to \infty$ (with ratio limit $1$). -/
theorem isLimitTheta_scThroughputFun_algThroughput {B T T_sym : ℝ → ℝ} {I : ℝ} (hI : 0 < I)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hB : ∀ᶠ W in Filter.atTop, B W ≠ 0) :
    IsLimitTheta Filter.atTop (fun W ↦ scThroughputFun B T I T_sym W)
      (fun W ↦ algThroughput B T I W) := by
  rw [isLimitTheta_iff]
  have hTne : ∀ᶠ W in Filter.atTop, T W ≠ 0 := hT.eventually (eventually_ne_atTop 0)
  have hAne : ∀ᶠ W in Filter.atTop, algThroughput B T I W ≠ 0 :=
    (hB.and hTne).mono fun W ⟨hBW, hTW⟩ ↦ by
      rw [algThroughput_eq]
      exact div_ne_zero (mul_ne_zero hI.ne' hBW) hTW
  exact ⟨1, one_pos, (Asymptotics.isEquivalent_iff_tendsto_one hAne).mp
    (isEquivalent_scThroughputFun_algThroughput hI hT hTsym hB)⟩

private lemma isLittleO_const_of_tendsto_atTop (c : ℝ) {T : ℝ → ℝ}
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop) :
    (fun _ : ℝ ↦ c) =o[Filter.atTop] T := by
  have hnorm : Filter.Tendsto (fun W ↦ ‖T W‖) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun W ↦ Real.norm_eq_abs (T W) ▸ le_abs_self (T W)) hT
  exact Asymptotics.isLittleO_const_left.mpr (Or.inr hnorm)

/-- Constant-$T_{\mathrm{sym}}$ asymptotic equivalence $SC_R(W) \sim A(W)$ as $W \to \infty$. -/
theorem isEquivalent_scThroughput_algThroughput {B T : ℝ → ℝ} {I : ℝ} (hI : 0 < I)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hB : ∀ᶠ W in Filter.atTop, B W ≠ 0) (T_sym : ℝ) :
    (fun W ↦ scThroughput B T I T_sym W) ~[Filter.atTop]
      fun W ↦ algThroughput B T I W :=
  isEquivalent_scThroughputFun_algThroughput hI hT
    (isLittleO_const_of_tendsto_atTop T_sym hT) hB

/-- If $B(W) = \omega(T(W))$ as $W \to \infty$, with processor rate $\mathcal{I} > 0$,
$T(W) \to \infty$, and $T_{\mathrm{sym}} = o(T)$, then $\lim_{W \to \infty} SC_R(W) = \infty$. -/
theorem tendsto_scThroughputFun_atTop_of_isLimitLittleOmega {B T T_sym : ℝ → ℝ} {I : ℝ}
    (hI : 0 < I) (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hBT : IsLimitLittleOmega Filter.atTop B T) :
    Filter.Tendsto (fun W ↦ scThroughputFun B T I T_sym W) Filter.atTop Filter.atTop := by
  have hcomp := tendsto_compDataRateFun_atTop_of_isLimitLittleOmega (inv_pos.mpr hI) hT hTsym hBT
  have h1 : (fun W ↦ compDataRateFun B T I⁻¹ T_sym W) =
      fun W ↦ scThroughputFun B T I T_sym W :=
    funext (compDataRateFun_inv_eq_scThroughputFun B T I T_sym)
  rwa [h1] at hcomp

/-- Constant-$T_{\mathrm{sym}}$ divergence $\lim_{W \to \infty} SC_R(W) = \infty$ when
$B(W) = \omega(T(W))$. -/
theorem tendsto_scThroughput_atTop_of_isLimitLittleOmega {B T : ℝ → ℝ} {I : ℝ} (hI : 0 < I)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hBT : IsLimitLittleOmega Filter.atTop B T) (T_sym : ℝ) :
    Filter.Tendsto (fun W ↦ scThroughput B T I T_sym W) Filter.atTop Filter.atTop :=
  tendsto_scThroughputFun_atTop_of_isLimitLittleOmega hI hT
    (isLittleO_const_of_tendsto_atTop T_sym hT) hBT

/-- If $B(W) = o(T(W))$ as $W \to \infty$, with processor rate $\mathcal{I} > 0$,
$T(W) \to \infty$, and $T_{\mathrm{sym}} = o(T)$, then $\lim_{W \to \infty} SC_R(W) = 0$. -/
theorem tendsto_scThroughputFun_zero_of_isLimitLittleO {B T T_sym : ℝ → ℝ} {I : ℝ}
    (hI : 0 < I) (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hTsym : T_sym =o[Filter.atTop] T)
    (hBT : IsLimitLittleO Filter.atTop B T) :
    Filter.Tendsto (fun W ↦ scThroughputFun B T I T_sym W) Filter.atTop (nhds 0) := by
  have hcomp := tendsto_compDataRateFun_zero_of_isLimitLittleO (inv_pos.mpr hI) hT hTsym hBT
  have h1 : (fun W ↦ compDataRateFun B T I⁻¹ T_sym W) =
      fun W ↦ scThroughputFun B T I T_sym W :=
    funext (compDataRateFun_inv_eq_scThroughputFun B T I T_sym)
  rwa [h1] at hcomp

/-- Constant-$T_{\mathrm{sym}}$ nullification $\lim_{W \to \infty} SC_R(W) = 0$ when
$B(W) = o(T(W))$. -/
theorem tendsto_scThroughput_zero_of_isLimitLittleO {B T : ℝ → ℝ} {I : ℝ} (hI : 0 < I)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hBT : IsLimitLittleO Filter.atTop B T) (T_sym : ℝ) :
    Filter.Tendsto (fun W ↦ scThroughput B T I T_sym W) Filter.atTop (nhds 0) :=
  tendsto_scThroughputFun_zero_of_isLimitLittleO hI hT
    (isLittleO_const_of_tendsto_atTop T_sym hT) hBT

end Bridges

end Papers.arxiv_2310_05794
