module
/- Source paper attribution (adapted work):
   Adapted in Lean 4 from Alain Albouy and Antonio Carlos Fernandes,
   https://arxiv.org/abs/2308.12901 (v2, (c) 2023 authors, CC BY 4.0
   https://creativecommons.org/licenses/by/4.0/), without warranties; no author endorsement
   implied (see README.md). -/
public import PaperLib.Dynamics.NBody.WintnerConley

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Papers.arxiv_2308_12901.PlanarFiveSigns

/-!
# Positive Semidefiniteness of the Planar Five-Body Shifted Wintner–Conley Matrix

Unconditional proof that $Z(m, q, \lambda) \, \mathrm{diag}(m)$ is positive semidefinite for every
positive-mass planar ($d \le 2$) five-body central configuration.

## Main declarations

- `Dynamics.posSemidef_shiftedWintnerConley_mul_diagonal_of_planar_five`: unconditional positive
  semidefiniteness of `shiftedWintnerConley m q lam * Matrix.diagonal m` for $N = 5$, positive
  masses, and `configDim q ≤ 2`.
- `Dynamics.exists_planar_five_centralConfig_posSemidef`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` (centered regular square plus center).

## Source correspondence

Fills the unconditional planar $5$-body positive-semidefiniteness pillar used in
`AlbouyFernandes_5bodies_v2.tex` (Section 1; Section 5).
-/
public section
open scoped Matrix RealInnerProductSpace
namespace Papers.«arxiv_2308_12901»
open _root_.Dynamics
namespace Dynamics
section PlanarEmbedding
private lemma fin5_univ_eq_five {e a b c d : Fin 5}
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({e, a, b, c, d} : Finset (Fin 5)) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_insert_of_notMem (by simp [hea, heb, hec, hed]),
    Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton, Fintype.card_fin]

private lemma fin5_sum_eq {e a b c d : Fin 5}
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (f : Fin 5 → ℝ) : (∑ i : Fin 5, f i) = f e + f a + f b + f c + f d := by
  rw [← fin5_univ_eq_five hea heb hec hed hab hac had hbc hbd hcd,
    Finset.sum_insert (by simp [hea, heb, hec, hed]), Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
    Finset.sum_singleton]; ring

private lemma planar_embed_of_configDim_eq_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Fin 5 → ℝ} (hm : totalMass m ≠ 0) {q : Fin 5 → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) (hdim : configDim q = 2) :
    ∃ p : Fin 5 → EuclideanSpace ℝ (Fin 2), (∀ i j, ‖p i - p j‖ = ‖q i - q j‖) ∧
      IsCentralConfigWith m p lam ∧ configDim p = 2 ∧
      shiftedWintnerConley m q lam = shiftedWintnerConley m p lam := by
  let V := vectorSpan ℝ (Set.range q)
  have hfin_V : Module.Finite ℝ V := Module.Finite.iff_fg.mpr <| by
    change (vectorSpan ℝ (Set.range q)).FG
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ q 0]
    exact Submodule.fg_span (Set.finite_range _)
  let b : OrthonormalBasis (Fin 2) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr (by rw [← configDim_def]; exact hdim))
  let qV : Fin 5 → V :=
    fun i ↦ ⟨q i - q 0, vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0)⟩
  let p : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦ b.repr (qV i)
  have hnorm : ∀ i j : Fin 5, ‖p i - p j‖ = ‖q i - q j‖ := fun i j ↦ by
    dsimp only [p, qV]; rw [← map_sub, b.repr.norm_map]
    exact congrArg norm (sub_sub_sub_cancel_right (q i) (q j) (q 0))
  let ιV : V →ₗᵢ[ℝ] E := { toLinearMap := V.subtype, norm_map' := fun _ ↦ rfl }
  have hqV_eq : ιV ∘ qV = fun i ↦ q i + (-q 0) := by
    ext i; change q i - q 0 = q i + (-q 0); rw [sub_eq_add_neg]
  have hqV : IsCentralConfigWith m qV lam := by
    rw [← isCentralConfigWith_comp_linearIsometry_iff ιV, hqV_eq]
    exact (isCentralConfigWith_add_const_iff hm (-q 0)).mpr hq
  refine ⟨p, hnorm, (isCentralConfigWith_comp_linearIsometry_iff b.repr.toLinearIsometry).mpr hqV,
    ?_, ?_⟩
  · change configDim (b.repr.toLinearIsometry ∘ qV) = 2
    rw [configDim_comp_linearIsometry, ← configDim_comp_linearIsometry ιV qV, hqV_eq,
      configDim_add_const]; exact hdim
  · ext i j; by_cases hij : i = j
    · subst hij; rw [shiftedWintnerConley_apply_self_eq_sum hm,
        shiftedWintnerConley_apply_self_eq_sum hm]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hnorm]
    · rw [shiftedWintnerConley_apply_ne m q lam hij,
        shiftedWintnerConley_apply_ne m p lam hij, hnorm]

private lemma collinear_of_orient2D_zero_four {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) {e a b c d : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hae : a ≠ e) (hbe : b ≠ e) (hce : c ≠ e) (hde : d ≠ e)
    (ho1 : orient2D (p a) (p b) (p c) = 0) (ho2 : orient2D (p a) (p b) (p d) = 0) :
    Collinear ℝ (Set.range (fun j : { j : Fin 5 // j ≠ e } ↦ p j.1)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨p a, p b - p a, ?_⟩
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2), orient2D (p a) (p b) x = 0 →
      ∃ r : ℝ, x = r • (p b - p a) +ᵥ p a := fun x hx ↦ by
    have hne : (p b) 0 - (p a) 0 ≠ 0 ∨ (p b) 1 - (p a) 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hp_ne hab (by rw [PiLp.ext_iff, Fin.forall_fin_two]; exact ⟨by linarith, by linarith⟩)
    rw [orient2D_def] at hx; rcases hne with hx0 | hx1
    · refine ⟨(x 0 - (p a) 0) / ((p b) 0 - (p a) 0), ?_⟩
      rw [PiLp.ext_iff, Fin.forall_fin_two]
      refine ⟨by simp [vadd_eq_add, div_mul_cancel₀ _ hx0], ?_⟩
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hx0]; linarith
    · refine ⟨(x 1 - (p a) 1) / ((p b) 1 - (p a) 1), ?_⟩
      rw [PiLp.ext_iff, Fin.forall_fin_two]
      refine ⟨?_, by simp [vadd_eq_add, div_mul_cancel₀ _ hx1]⟩
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hx1]; linarith
  have hj_mem : j = a ∨ j = b ∨ j = c ∨ j = d := by
    simpa [hj, ← fin5_univ_eq_five hae.symm hbe.symm hce.symm hde.symm hab hac had hbc hbd hcd]
      using Finset.mem_univ j
  change ∃ r : ℝ, p j = r • (p b - p a) +ᵥ p a
  rcases hj_mem with rfl | rfl | rfl | rfl <;>
    [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact hpt (p j) ho1; exact hpt (p j) ho2]

private lemma noFourCollinear_of_planar_five
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (hdim : configDim p = 2) : NoFourCollinear p := by
  refine fun {a b c d} hab hac had hbc hbd hcd ↦ ?_; by_contra h0; push Not at h0
  obtain ⟨e, hae, hbe, hce, hde⟩ : ∃ e : Fin 5, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | contradiction | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ |
        exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩
  exact not_subconfig_collinear_of_noncollinear_centralConfig hm (by decide) hp (by omega) e
    (collinear_of_orient2D_zero_four (fun _ _ h ↦ hp.isCollisionFree.ne h)
      hab hac had hbc hbd hcd hae hbe hce hde h0.1 h0.2.1)

end PlanarEmbedding

section KLAIdentity

private lemma exists_pos_quadForm_of_nonregular
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (hdim : configDim p = 2) :
    ∃ w : Fin 5 → ℝ,
      0 < dotProduct w ((shiftedWintnerConley m p lam * Matrix.diagonal m) *ᵥ w) := by
  have hne : ¬ ∀ i j k l : Fin 5, i ≠ j → k ≠ l → ‖p i - p j‖ = ‖p k - p l‖ := fun heq ↦ by
    have := configDim_eq_of_equilateral hp.isCollisionFree heq; omega
  have htr : 0 < ∑ i : Fin 5, shiftedWintnerConley m p lam i i := by
    simpa [Matrix.trace, Matrix.diag] using (trace_shiftedWintnerConley_nonneg hm hp).lt_of_ne'
      ((trace_shiftedWintnerConley_eq_zero_iff hm hp).not.mpr hne)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 5, 0 < shiftedWintnerConley m p lam i₀ i₀ := by
    by_contra hle; push Not at hle
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hle i]
  refine ⟨Pi.single i₀ 1, ?_⟩
  rw [dotProduct, Finset.sum_eq_single i₀]
  · simpa [Matrix.mulVec_single, Matrix.mul_diagonal] using mul_pos hi₀ (hm i₀)
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma quadForm_affine_shift {m : Fin 5 → ℝ} (hm : totalMass m ≠ 0)
    {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ} (hp : IsCentralConfigWith m p lam)
    {e a b c d : Fin 5} (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ho : orient2D (p e) (p a) (p b) ≠ 0) (u : Fin 5 → ℝ) :
    ∃ x₀ x₁ : ℝ, dotProduct u ((shiftedWintnerConley m p lam * Matrix.diagonal m) *ᵥ u) =
      x₀ ^ 2 * (shiftedWintnerConley m p lam * Matrix.diagonal m) c c +
        2 * (x₀ * x₁) * (shiftedWintnerConley m p lam * Matrix.diagonal m) c d +
        x₁ ^ 2 * (shiftedWintnerConley m p lam * Matrix.diagonal m) d d := by
  let Z := shiftedWintnerConley m p lam; let A := Z * Matrix.diagonal m
  let D := orient2D (p e) (p a) (p b)
  let f : Fin 5 → ℝ := (u e / D) • (fun i ↦ orient2D (p a) (p b) (p i)) +
    (u a / D) • (fun i ↦ orient2D (p b) (p e) (p i)) +
    (u b / D) • (fun i ↦ orient2D (p e) (p a) (p i))
  have hf_ker : f ᵥ* Z = 0 := by
    simp only [f, Z, Matrix.add_vecMul, Matrix.smul_vecMul,
      affine_vecMul_shiftedWintnerConley_eq_zero hm hp, smul_zero, add_zero]
  have hf_A : f ᵥ* A = 0 := by simp [A, ← Matrix.vecMul_vecMul, hf_ker]
  have hA_symm : A.IsSymm := isSymm_shiftedWintnerConley_mul_diagonal m p lam
  have hAf : A *ᵥ f = 0 := by
    rw [← hA_symm.eq, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, hf_A]
  let u' : Fin 5 → ℝ := u - f
  have hquad_eq : dotProduct u (A *ᵥ u) = dotProduct u' (A *ᵥ u') := by
    dsimp only [u']; rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hAf,
      dotProduct_zero, dotProduct_zero, Matrix.dotProduct_mulVec f, hf_A, zero_dotProduct]; ring
  have hu'e : u' e = 0 := by
    simp only [u', Pi.sub_apply, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D,
      orient2D_self_right, orient2D_self_mid, mul_zero, add_zero]
    rw [orient2D_cyclic (p a) (p b) (p e), orient2D_cyclic (p b) (p e) (p a),
      div_mul_cancel₀ _ ho, sub_self]
  have hu'a : u' a = 0 := by
    simp only [u', Pi.sub_apply, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D,
      orient2D_self_mid, orient2D_self_right, mul_zero, zero_add, add_zero]
    rw [orient2D_cyclic (p b) (p e) (p a), div_mul_cancel₀ _ ho, sub_self]
  have hu'b : u' b = 0 := by
    simp only [u', Pi.sub_apply, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, D,
      orient2D_self_right, orient2D_self_mid, mul_zero, zero_add, div_mul_cancel₀ _ ho, sub_self]
  have hsum_pair : ∀ g : Fin 5 → ℝ, (∑ i : Fin 5, u' i * g i) = u' c * g c + u' d * g d :=
    fun g ↦ by rw [fin5_sum_eq hea heb hec hed hab hac had hbc hbd hcd, hu'e, hu'a, hu'b]; ring
  have hrow : ∀ x : Fin 5, (A *ᵥ u') x = A x c * u' c + A x d * u' d := fun x ↦ by
    simp only [Matrix.mulVec, dotProduct, mul_comm (A x _)]; exact hsum_pair (fun j ↦ A x j)
  refine ⟨u' c, u' d, hquad_eq.trans ?_⟩
  rw [dotProduct, hsum_pair, hrow c, hrow d, hA_symm.apply c d]; ring

private lemma minor_neg_of_indefinite_two_by_two {a b c x0 x1 y0 y1 : ℝ}
    (hneg : x0 ^ 2 * a + 2 * (x0 * x1) * b + x1 ^ 2 * c < 0)
    (hpos : 0 < y0 ^ 2 * a + 2 * (y0 * y1) * b + y1 ^ 2 * c) : a * c - b ^ 2 < 0 := by
  by_contra hge; push Not at hge
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · nlinarith [mul_pos (neg_pos.mpr ha) hpos, sq_nonneg (a * y0 + b * y1),
      mul_nonneg hge (sq_nonneg y1)]
  · have hb : b = 0 := by nlinarith [sq_nonneg b]
    rw [hb] at hneg hpos; simp only [mul_zero, zero_add, add_zero] at hneg hpos
    rcases le_or_gt c 0 with hc | hc <;> nlinarith
  · nlinarith [mul_neg_of_pos_of_neg ha hneg, sq_nonneg (a * x0 + b * x1),
      mul_nonneg hge (sq_nonneg x1)]

private lemma kla_det_identity {m : Fin 5 → ℝ} (hm : totalMass m ≠ 0)
    {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ} (hp : IsCentralConfigWith m p lam)
    {e a b c d : Fin 5} (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - lam / totalMass m
    let A := shiftedWintnerConley m p lam * Matrix.diagonal m
    orient2D (p e) (p a) (p b) * (m e * (A c c * A d d - A c d ^ 2) * orient2D (p e) (p c) (p d)) =
      orient2D (p e) (p a) (p b) *
        ((m e * m a * m b * m c * m d) * (S a c * S b d - S a d * S b c) *
          orient2D (p e) (p a) (p b)) := by
  intro S A; let Z := shiftedWintnerConley m p lam
  have heq_e : ∀ u v k : Fin 5, u ≠ v → u ≠ c → u ≠ d → v ≠ c → v ≠ d → e ≠ u → e ≠ v →
      (k = c ∨ k = d) → orient2D (p e) (p u) (p c) * Z c k + orient2D (p e) (p u) (p d) * Z d k =
        orient2D (p e) (p u) (p v) * (m v * S v k) := fun u v k huv huc hud hvc hvd heu hev hk ↦ by
    have h0 := congr_fun (affine_vecMul_shiftedWintnerConley_eq_zero hm hp (p e) (p u)) k
    simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Pi.zero_apply] at h0
    rw [fin5_sum_eq heu hev hec hed huv huc hud hvc hvd hcd] at h0
    have hvk : v ≠ k := hk.elim (· ▸ hvc) (· ▸ hvd)
    simp only [orient2D_self_mid, orient2D_self_right, zero_mul, zero_add, add_zero,
      shiftedWintnerConley_apply_ne m p lam hvk] at h0; dsimp only [S]; linarith
  have heq_ea := fun k hk ↦ heq_e a b k hab hac had hbc hbd hea heb hk
  have heq_eb := fun k hk ↦ heq_e b a k hab.symm hbc hbd hac had heb hea hk
  have hM_det : orient2D (p e) (p a) (p c) * orient2D (p e) (p b) (p d) -
      orient2D (p e) (p a) (p d) * orient2D (p e) (p b) (p c) =
      orient2D (p e) (p a) (p b) * orient2D (p e) (p c) (p d) := by simp only [orient2D_def]; ring
  have hdet_mul : (orient2D (p e) (p a) (p c) * orient2D (p e) (p b) (p d) -
        orient2D (p e) (p a) (p d) * orient2D (p e) (p b) (p c)) * (Z c c * Z d d - Z c d * Z d c) =
      (orient2D (p e) (p a) (p b) * (m b * S b c)) * (orient2D (p e) (p b) (p a) * (m a * S a d)) -
        (orient2D (p e) (p a) (p b) * (m b * S b d)) *
          (orient2D (p e) (p b) (p a) * (m a * S a c)) := by
    rw [← heq_ea c (Or.inl rfl), ← heq_eb d (Or.inr rfl), ← heq_ea d (Or.inr rfl),
      ← heq_eb c (Or.inl rfl)]; ring
  have hA_symm : A.IsSymm := isSymm_shiftedWintnerConley_mul_diagonal m p lam
  have hminor : A c c * A d d - A c d ^ 2 = m c * m d * (Z c c * Z d d - Z c d * Z d c) := by
    rw [show A c d ^ 2 = A c d * A d c by rw [hA_symm.apply c d]; ring]
    simp only [A, Z, Matrix.mul_diagonal]; ring
  rw [hM_det, orient2D_swap_bc (p e) (p a) (p b)] at hdet_mul
  rw [hminor]; linear_combination (m e * m c * m d) * hdet_mul

private lemma isKLAPlanarFive_of_not_posSemidef
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (hdim : configDim p = 2)
    (hnot : ¬ (shiftedWintnerConley m p lam * Matrix.diagonal m).PosSemidef) :
    IsKLAPlanarFive p (lam / totalMass m) := by
  refine fun {e a b c d} hea heb hec hed hab hac had hbc hbd hcd ↦ ?_
  let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - lam / totalMass m
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  let A := shiftedWintnerConley m p lam * Matrix.diagonal m
  have hA_symm : A.IsSymm := isSymm_shiftedWintnerConley_mul_diagonal m p lam
  obtain ⟨v, hv⟩ : ∃ v : Fin 5 → ℝ, dotProduct v (A *ᵥ v) < 0 := by
    by_contra hall; push Not at hall
    exact hnot (Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hA_symm, fun x ↦ by simpa [star_trivial] using hall x⟩)
  obtain ⟨w, hw⟩ := exists_pos_quadForm_of_nonregular hm hp hdim
  have hkla1 := kla_det_identity hM hp hea heb hec hed hab hac had hbc hbd hcd
  have hkla2 := kla_det_identity hM hp hec hed hea heb hcd hac.symm hbc.symm had.symm hbd.symm hab
  have hm_prod_pos : 0 < m e * m a * m b * m c * m d :=
    mul_pos (mul_pos (mul_pos (mul_pos (hm e) (hm a)) (hm b)) (hm c)) (hm d)
  let qfs := quadForm_affine_shift hM hp hea heb hec hed hab hac had hbc hbd hcd
  refine ⟨fun ho1 ho2 ↦ ?_, fun ho1 ho2 ↦ ?_, fun ho1 ho2 ↦ ?_⟩
  · have hmul := mul_left_cancel₀ ho1 hkla1
    obtain ⟨_, _, hv_eq⟩ := qfs ho1 v; obtain ⟨_, _, hw_eq⟩ := qfs ho1 w
    have hminor := minor_neg_of_indefinite_two_by_two (hv_eq ▸ hv) (hw_eq ▸ hw)
    let d1 := orient2D (p e) (p a) (p b); let d2 := orient2D (p e) (p c) (p d)
    have hrhs_lt : ((m e * m a * m b * m c * m d) * d1 ^ 2) *
        ((S a c * S b d - S a d * S b c) * (d1 * d2)) < 0 := by
      rw [show ((m e * m a * m b * m c * m d) * d1 ^ 2) *
          ((S a c * S b d - S a d * S b c) * (d1 * d2)) =
          (m e * (A c c * A d d - A c d ^ 2)) * (d1 * d2) ^ 2 by
        linear_combination -(d1 ^ 2 * d2 * hmul)]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hm e) hminor)
        (sq_pos_of_ne_zero (mul_ne_zero ho1 ho2))
    exact (mul_neg_iff.mp hrhs_lt).elim (·.2)
      (fun ⟨h, _⟩ ↦ absurd h (mul_pos hm_prod_pos (sq_pos_of_ne_zero ho1)).not_gt)
  · have hmul := mul_left_cancel₀ ho1 hkla1; rw [ho2, mul_zero] at hmul
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul.symm).resolve_right ho1)).resolve_left
      hm_prod_pos.ne'
  · have hmul := mul_left_cancel₀ ho2 hkla2; rw [ho1, mul_zero] at hmul
    have h0 : S c a * S d b - S c b * S d a = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hmul.symm).resolve_right ho2)).resolve_left
        (by nlinarith : m e * m c * m d * m a * m b ≠ 0)
    have hsymm : ∀ x y, S x y = S y x := fun x y ↦ by dsimp [S]; rw [norm_sub_rev]
    rw [hsymm c a, hsymm d b, hsymm c b, hsymm d a] at h0; linarith

end KLAIdentity

section Case2Elimination

private lemma norm_linComb_sq (b d : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    ‖x • b + y • d‖ ^ 2 = x ^ 2 * ‖b‖ ^ 2 + x * y * (2 * inner ℝ b d) + y ^ 2 * ‖d‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring

private lemma inner_ge_half_sq_of_sub_le {u v : EuclideanSpace ℝ (Fin 2)} (h : ‖u - v‖ ≤ ‖v‖) :
    ‖u‖ ^ 2 ≤ 2 * inner ℝ u v := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2; rw [norm_sub_sq_real] at hsq; linarith

private lemma no_min_ray_subcase1 {b d c : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hα : 0 < α) (hα_half : α ≤ 1 / 2) (hβ_lt : β < 1) (hsum : 1 < α + β)
    (hc : c = α • b + β • d) (hbd_b : ‖b - d‖ ≤ ‖b‖) (hbd_d : ‖b - d‖ ≤ ‖d‖)
    (h_ac : ‖c‖ ^ 2 < 4 * ‖d - c‖ ^ 2) (h_ab : ‖d‖ ^ 2 < 4 * ‖d - c‖ ^ 2) : False := by
  have h1 : ‖b‖ ^ 2 ≤ 2 * inner ℝ b d := inner_ge_half_sq_of_sub_le hbd_d
  have h2 : ‖d‖ ^ 2 ≤ 2 * inner ℝ b d := by
    rw [real_inner_comm]; exact inner_ge_half_sq_of_sub_le (by rwa [norm_sub_rev])
  have hdc_eq : ‖d - c‖ ^ 2 =
      α ^ 2 * ‖b‖ ^ 2 - α * (1 - β) * (2 * inner ℝ b d) + (1 - β) ^ 2 * ‖d‖ ^ 2 := by
    rw [hc, show d - (α • b + β • d) = (-α) • b + (1 - β) • d by module, norm_linComb_sq]; ring
  have hc_eq : ‖c‖ ^ 2 = α ^ 2 * ‖b‖ ^ 2 + α * β * (2 * inner ℝ b d) + β ^ 2 * ‖d‖ ^ 2 := by
    rw [hc, norm_linComb_sq]
  have hB2 : 0 < 4 * ‖d - c‖ ^ 2 - ‖d‖ ^ 2 := by linarith
  have hA2 : 0 < 4 * ‖d - c‖ ^ 2 - ‖c‖ ^ 2 := by linarith
  rcases le_or_gt (‖b‖ ^ 2) (‖d‖ ^ 2) with hbd_ord | hbd_ord
  · have h_bd : α * (1 - β) * ‖d‖ ^ 2 ≤ α * (1 - β) * (2 * inner ℝ b d) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hα.le (by linarith))
    have h_u : 4 * (α ^ 2 - α * (1 - β) + (1 - β) ^ 2) < 1 := by nlinarith
    have hd_pos : 0 < ‖d‖ ^ 2 := by nlinarith [norm_nonneg d]
    nlinarith [mul_le_mul_of_nonneg_left hbd_ord (sq_nonneg α)]
  · rcases le_or_gt (3 * (α + β)) 4 with h34 | h34
    · let s := α + β - 1; let w := 1 - β; let y := 1 / 2 - α
      have hs : 0 < s := sub_pos.mpr hsum; have hw : 0 < w := sub_pos.mpr hβ_lt
      have hy : 0 ≤ y := sub_nonneg.mpr hα_half
      have hA2_ub : 4 * s * (4 * ‖d - c‖ ^ 2 - ‖c‖ ^ 2) ≤ 4 * s * (3 * α ^ 2 * ‖b‖ ^ 2 -
          α * (4 - 3 * β) * ‖b‖ ^ 2 + (4 * w ^ 2 - β ^ 2) * ‖d‖ ^ 2) := by
        rw [← sub_nonneg, show 4 * s * (3 * α ^ 2 * ‖b‖ ^ 2 - α * (4 - 3 * β) * ‖b‖ ^ 2 +
            (4 * w ^ 2 - β ^ 2) * ‖d‖ ^ 2) - 4 * s * (4 * ‖d - c‖ ^ 2 - ‖c‖ ^ 2) =
            4 * s * α * (4 - 3 * β) * (2 * inner ℝ b d - ‖b‖ ^ 2) by
          rw [hdc_eq, hc_eq]; dsimp only [w]; ring]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hα.le) (by linarith))
          (sub_nonneg.mpr h1)
      have hB2_ub : (4 - 3 * α - 3 * β) * (4 * ‖d - c‖ ^ 2 - ‖d‖ ^ 2) ≤ (4 - 3 * α - 3 * β) *
          (4 * α ^ 2 * ‖b‖ ^ 2 - 4 * α * w * ‖b‖ ^ 2 + (4 * w ^ 2 - 1) * ‖d‖ ^ 2) := by
        rw [← sub_nonneg, show (4 - 3 * α - 3 * β) * (4 * α ^ 2 * ‖b‖ ^ 2 - 4 * α * w * ‖b‖ ^ 2 +
            (4 * w ^ 2 - 1) * ‖d‖ ^ 2) - (4 - 3 * α - 3 * β) * (4 * ‖d - c‖ ^ 2 - ‖d‖ ^ 2) =
            (4 - 3 * α - 3 * β) * (4 * α * w) * (2 * inner ℝ b d - ‖b‖ ^ 2) by
          rw [hdc_eq]; dsimp only [w]; ring]
        exact mul_nonneg (mul_nonneg (by linarith) (mul_nonneg (by linarith) hw.le))
          (sub_nonneg.mpr h1)
      have hcomb_eq : -(4 * s * (3 * α ^ 2 * ‖b‖ ^ 2 - α * (4 - 3 * β) * ‖b‖ ^ 2 +
            (4 * w ^ 2 - β ^ 2) * ‖d‖ ^ 2) + (4 - 3 * α - 3 * β) * (4 * α ^ 2 * ‖b‖ ^ 2 -
            4 * α * w * ‖b‖ ^ 2 + (4 * w ^ 2 - 1) * ‖d‖ ^ 2)) =
          (6 * s ^ 2 + 4 * y ^ 2 + 2 * s * w + 10 * s * y + 8 * w * y) * ‖d‖ ^ 2 := by
        dsimp only [s, w, y]; ring
      linarith [mul_pos (by linarith : 0 < 4 * s) hA2,
        mul_nonneg (by linarith : 0 ≤ 4 - 3 * α - 3 * β) hB2.le, (by positivity :
          0 ≤ (6 * s ^ 2 + 4 * y ^ 2 + 2 * s * w + 10 * s * y + 8 * w * y) * ‖d‖ ^ 2)]
    · have h4rd : ‖b‖ ^ 2 ≤ 4 * ‖d‖ ^ 2 := by
        have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b d) 2
        rw [sq_abs] at hle; nlinarith [pow_le_pow_left₀ (sq_nonneg _) h1 2]
      have hA2_le : 0 < α * (3 * α + 3 * β - 4) * ‖b‖ ^ 2 +
          (4 * (1 - β) ^ 2 - β ^ 2) * ‖d‖ ^ 2 := by
        have h_bd := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα.le (by linarith : 0 ≤ 4 - 3 * β))
        rw [hdc_eq, hc_eq] at hA2; linarith
      have hβ56 : 5 / 6 < β := by linarith
      have hcoeff : 4 * (α * (3 * α + 3 * β - 4)) + (4 * (1 - β) ^ 2 - β ^ 2) < 0 := by
        nlinarith [sq_nonneg (α - 1 / 2)]
      nlinarith [mul_nonneg (mul_nonneg hα.le (by linarith : 0 ≤ 3 * α + 3 * β - 4))
        (by linarith : 0 ≤ 4 * ‖d‖ ^ 2 - ‖b‖ ^ 2)]

private lemma sos_coeff_common (u v w : ℝ) :
    let one := 2 * (u + v + w); let a := 2 * u + v + w; let b := 2 * u + 2 * v + w
    let c2r := a ^ 2 + b ^ 2 + a * b; let c2p := a * b; let br := 3 * (a + b) / 2
    let bp := (a + b) / 2; let Ar := 3 * one ^ 2 - 4 * br * one + 4 * c2r
    let Ap := one ^ 2 - 4 * bp * one + 4 * c2p; let Br := 2 * one - a - b; let Bp := -(a + b)
    let Cr := 4 * (a ^ 2 - a * w + w ^ 2) - c2r; let Cp := 4 * -(a * w) - c2p;
    (-(2 * one * (c2r * Ar - (br * one - c2r) ^ 2) + one * (3 * (a + b) - one) *
          (2 * c2r * Br - one * (a + b) ^ 2) + 4 * v * c2r * Cr) =
        4 * w * (w ^ 2 - 4 * u ^ 2) ^ 2 +
          u * (2 * w ^ 2 - 8 * u ^ 2 - 6 * v * w + 9 / 4 * v ^ 2) ^ 2 + 4 * v ^ 2 * w ^ 3 +
          88 * v ^ 3 * w ^ 2 + 136 * v ^ 4 * w + 44 * v ^ 5 + 119 * u * v ^ 2 * w ^ 2 +
          455 * u * v ^ 3 * w + 2415 / 16 * u * v ^ 4 + 364 * u ^ 2 * v ^ 2 * w +
          128 * u ^ 2 * v ^ 3) ∧
      (-(2 * one * (c2p * Ap - (bp * one - c2p) ^ 2) +
            one * (3 * (a + b) - one) * (2 * c2p * Bp) + 4 * v * c2p * Cp) =
        36 * w ^ 5 + 272 * v * w ^ 4 + 788 * v ^ 2 * w ^ 3 + 1092 * v ^ 3 * w ^ 2 +
          728 * v ^ 4 * w + 188 * v ^ 5 + 324 * u * w ^ 4 + 1928 * u * v * w ^ 3 +
          4108 * u * v ^ 2 * w ^ 2 + 3716 * u * v ^ 3 * w + 1212 * u * v ^ 4 +
          1152 * u ^ 2 * w ^ 3 + 5040 * u ^ 2 * v * w ^ 2 + 6988 * u ^ 2 * v ^ 2 * w +
          3076 * u ^ 2 * v ^ 3 + 2016 * u ^ 3 * w ^ 2 + 5728 * u ^ 3 * v * w +
          3844 * u ^ 3 * v ^ 2 + 1728 * u ^ 4 * w + 2368 * u ^ 4 * v + 576 * u ^ 5) ∧
      (-(2 * one * (c2r * Ap + c2p * Ar - 2 * (br * one - c2r) * (bp * one - c2p)) +
            one * (3 * (a + b) - one) * (2 * (c2r * Bp + c2p * Br)) +
            4 * v * (c2r * Cp + c2p * Cr)) =
        88 * w ^ 5 + 672 * v * w ^ 4 + 2024 * v ^ 2 * w ^ 3 + 2992 * v ^ 3 * w ^ 2 +
          2148 * v ^ 4 * w + 596 * v ^ 5 + 792 * u * w ^ 4 + 4816 * u * v * w ^ 3 +
          10712 * u * v ^ 2 * w ^ 2 + 10264 * u * v ^ 3 * w + 3540 * u * v ^ 4 +
          2848 * u ^ 2 * w ^ 3 + 12800 * u ^ 2 * v * w ^ 2 + 18456 * u ^ 2 * v ^ 2 * w +
          8456 * u ^ 2 * v ^ 3 + 5088 * u ^ 3 * w ^ 2 + 14816 * u ^ 3 * v * w +
          10184 * u ^ 3 * v ^ 2 + 4480 * u ^ 4 * w + 6208 * u ^ 4 * v + 1536 * u ^ 5) :=
  ⟨by ring, by ring, by ring⟩

private lemma sos_coeff_le (u v w : ℝ) :
    let one := 2 * (u + v + w); let a := 2 * u + v + w; let b := 2 * u + 2 * v + w
    let c2r := a ^ 2 + b ^ 2 + a * b; let c2s := a ^ 2 + a * b; let c2p := a * b
    let br := 3 * (a + b) / 2; let bs := (3 * a + b) / 2; let bp := (a + b) / 2
    let Ar := 3 * one ^ 2 - 4 * br * one + 4 * c2r; let As := 2 * one ^ 2 - 4 * bs * one + 4 * c2s
    let Ap := one ^ 2 - 4 * bp * one + 4 * c2p; let Br := 2 * one - a - b; let Bs := one - a - b
    let Bp := -(a + b); let Cr := 4 * (a ^ 2 - a * w + w ^ 2) - c2r
    let Cs := 4 * (a ^ 2 - a * w) - c2s; let Cp := 4 * -(a * w) - c2p;
    (-(2 * one * (c2s * As - (bs * one - c2s) ^ 2) + one * (3 * (a + b) - one) *
          (2 * c2s * Bs - one * a ^ 2) + 4 * v * c2s * Cs) =
        32 * w ^ 5 + 220 * v * w ^ 4 + 584 * v ^ 2 * w ^ 3 + 752 * v ^ 3 * w ^ 2 + 472 * v ^ 4 * w +
          116 * v ^ 5 + 280 * u * w ^ 4 + 1528 * u * v * w ^ 3 + 2992 * u * v ^ 2 * w ^ 2 +
          2508 * u * v ^ 3 * w + 764 * u * v ^ 4 + 992 * u ^ 2 * w ^ 3 + 3964 * u ^ 2 * v * w ^ 2 +
          5004 * u ^ 2 * v ^ 2 * w + 2008 * u ^ 2 * v ^ 3 + 1768 * u ^ 3 * w ^ 2 +
          4496 * u ^ 3 * v * w + 2668 * u ^ 3 * v ^ 2 + 1568 * u ^ 4 * w + 1840 * u ^ 4 * v +
          544 * u ^ 5) ∧
      (-(2 * one * (c2r * As + c2s * Ar - 2 * (br * one - c2r) * (bs * one - c2s)) +
            one * (3 * (a + b) - one) * (2 * (c2r * Bs + c2s * Br) - 2 * one * (a + b) * a) +
            4 * v * (c2r * Cs + c2s * Cr)) =
        48 * w ^ 5 + 336 * v * w ^ 4 + 980 * v ^ 2 * w ^ 3 + 1428 * v ^ 3 * w ^ 2 +
          1008 * v ^ 4 * w + 272 * v ^ 5 + 400 * u * w ^ 4 + 2328 * u * v * w ^ 3 +
          5108 * u * v ^ 2 * w ^ 2 + 4808 * u * v ^ 3 * w + 1592 * u * v ^ 4 +
          1392 * u ^ 2 * w ^ 3 + 6104 * u ^ 2 * v * w ^ 2 + 8584 * u ^ 2 * v ^ 2 * w +
          3704 * u ^ 2 * v ^ 3 + 2512 * u ^ 3 * w ^ 2 + 7008 * u ^ 3 * v * w +
          4424 * u ^ 3 * v ^ 2 + 2304 * u ^ 4 * w + 2848 * u ^ 4 * v + 832 * u ^ 5) ∧
      (-(2 * one * (c2s * Ap + c2p * As - 2 * (bs * one - c2s) * (bp * one - c2p)) +
            one * (3 * (a + b) - one) * (2 * (c2s * Bp + c2p * Bs)) +
            4 * v * (c2s * Cp + c2p * Cs)) =
        80 * w ^ 5 + 576 * v * w ^ 4 + 1588 * v ^ 2 * w ^ 3 + 2108 * v ^ 3 * w ^ 2 +
          1356 * v ^ 4 * w + 340 * v ^ 5 + 720 * u * w ^ 4 + 4088 * u * v * w ^ 3 +
          8300 * u * v ^ 2 * w ^ 2 + 7192 * u * v ^ 3 * w + 2260 * u * v ^ 4 +
          2576 * u ^ 2 * w ^ 3 + 10744 * u ^ 2 * v * w ^ 2 + 14176 * u ^ 2 * v ^ 2 * w +
          5960 * u ^ 2 * v ^ 3 + 4560 * u ^ 3 * w ^ 2 + 12304 * u ^ 3 * v * w +
          7816 * u ^ 3 * v ^ 2 + 3968 * u ^ 4 * w + 5120 * u ^ 4 * v + 1344 * u ^ 5) :=
  ⟨by ring, by ring, by ring⟩

private lemma sos_coeff_ge (u v w : ℝ) :
    let one := 2 * (u + v + w); let a := 2 * u + v + w; let b := 2 * u + 2 * v + w
    let c2r := a ^ 2 + b ^ 2 + a * b; let c2s := b ^ 2 + a * b; let c2p := a * b
    let br := 3 * (a + b) / 2; let bs := (a + 3 * b) / 2; let bp := (a + b) / 2
    let Ar := 3 * one ^ 2 - 4 * br * one + 4 * c2r; let As := 2 * one ^ 2 - 4 * bs * one + 4 * c2s
    let Ap := one ^ 2 - 4 * bp * one + 4 * c2p; let Br := 2 * one - a - b; let Bs := one - a - b
    let Bp := -(a + b); let Cr := 4 * (a ^ 2 - a * w + w ^ 2) - c2r
    let Cs := 4 * (w ^ 2 - a * w) - c2s; let Cp := 4 * -(a * w) - c2p;
    (-(2 * one * (c2s * As - (bs * one - c2s) ^ 2) + one * (3 * (a + b) - one) *
          (2 * c2s * Bs - one * b ^ 2) + 4 * v * c2s * Cs) =
        32 * w ^ 5 + 252 * v * w ^ 4 + 832 * v ^ 2 * w ^ 3 + 1388 * v ^ 3 * w ^ 2 +
          1120 * v ^ 4 * w + 332 * v ^ 5 + 280 * u * w ^ 4 + 1832 * u * v * w ^ 3 +
          4568 * u * v ^ 2 * w ^ 2 + 4916 * u * v ^ 3 * w + 1820 * u * v ^ 4 +
          992 * u ^ 2 * w ^ 3 + 4956 * u ^ 2 * v * w ^ 2 + 8052 * u ^ 2 * v ^ 2 * w +
          4004 * u ^ 2 * v ^ 3 + 1768 * u ^ 3 * w ^ 2 + 5824 * u ^ 3 * v * w +
          4420 * u ^ 3 * v ^ 2 + 1568 * u ^ 4 * w + 2448 * u ^ 4 * v + 544 * u ^ 5) ∧
      (-(2 * one * (c2r * As + c2s * Ar - 2 * (br * one - c2r) * (bs * one - c2s)) +
            one * (3 * (a + b) - one) * (2 * (c2r * Bs + c2s * Br) - 2 * one * (a + b) * b) +
            4 * v * (c2r * Cs + c2s * Cr)) =
        48 * w ^ 5 + 336 * v * w ^ 4 + 1052 * v ^ 2 * w ^ 3 + 1740 * v ^ 3 * w ^ 2 +
          1412 * v ^ 4 * w + 412 * v ^ 5 + 400 * u * w ^ 4 + 2440 * u * v * w ^ 3 +
          5932 * u * v ^ 2 * w ^ 2 + 6312 * u * v ^ 3 * w + 2260 * u * v ^ 4 +
          1392 * u ^ 2 * w ^ 3 + 6696 * u ^ 2 * v * w ^ 2 + 10600 * u ^ 2 * v ^ 2 * w +
          5008 * u ^ 2 * v ^ 3 + 2512 * u ^ 3 * w ^ 2 + 8000 * u ^ 3 * v * w +
          5688 * u ^ 3 * v ^ 2 + 2304 * u ^ 4 * w + 3360 * u ^ 4 * v + 832 * u ^ 5) ∧
      (-(2 * one * (c2s * Ap + c2p * As - 2 * (bs * one - c2s) * (bp * one - c2p)) +
            one * (3 * (a + b) - one) * (2 * (c2s * Bp + c2p * Bs)) +
            4 * v * (c2s * Cp + c2p * Cs)) =
        80 * w ^ 5 + 640 * v * w ^ 4 + 2012 * v ^ 2 * w ^ 3 + 3068 * v ^ 3 * w ^ 2 +
          2248 * v ^ 4 * w + 632 * v ^ 5 + 720 * u * w ^ 4 + 4584 * u * v * w ^ 3 +
          10628 * u * v ^ 2 * w ^ 2 + 10504 * u * v ^ 3 * w + 3704 * u * v ^ 4 +
          2576 * u ^ 2 * w ^ 3 + 12136 * u ^ 2 * v * w ^ 2 + 18256 * u ^ 2 * v ^ 2 * w +
          8648 * u ^ 2 * v ^ 3 + 4560 * u ^ 3 * w ^ 2 + 13968 * u ^ 3 * v * w +
          10056 * u ^ 3 * v ^ 2 + 3968 * u ^ 4 * w + 5824 * u ^ 4 * v + 1344 * u ^ 5) :=
  ⟨by ring, by ring, by ring⟩

private lemma sos_quad_decomp_le (a b w v r s p : ℝ) :
    let rb2 := r + s; let rd2 := r; let bd2 := r + s + p
    let c2 := a ^ 2 * rb2 + b ^ 2 * rd2 + a * b * bd2; let L := a * rb2 + b * rd2
    let bdc := L + (a + b) * bd2 / 2; let dc2 := a ^ 2 * rb2 - a * w * bd2 + w ^ 2 * rd2
    let c2r := a ^ 2 + b ^ 2 + a * b; let c2s := a ^ 2 + a * b; let c2p := a * b
    let br := 3 * (a + b) / 2; let bs := (3 * a + b) / 2; let bp := (a + b) / 2
    let Ar := 3 - 4 * br + 4 * c2r; let As := 2 - 4 * bs + 4 * c2s; let Ap := 1 - 4 * bp + 4 * c2p
    let Br := 2 - a - b; let Bs := 1 - a - b; let Bp := -(a + b)
    let Cr := 4 * (a ^ 2 - a * w + w ^ 2) - c2r; let Cs := 4 * (a ^ 2 - a * w) - c2s
    let Cp := 4 * -(a * w) - c2p;
    -(2 * (c2 * (rb2 + rd2 + bd2 - 4 * bdc + 4 * c2) - (bdc - c2) ^ 2) +
        (3 * (a + b) - 1) * (2 * c2 * (rb2 + rd2 - (a + b) * bd2) - L ^ 2) +
        4 * v * c2 * (4 * dc2 - c2)) =
      -(2 * (c2r * Ar - (br - c2r) ^ 2) + (3 * (a + b) - 1) * (2 * c2r * Br - (a + b) ^ 2) +
          4 * v * c2r * Cr) * r ^ 2 +
        -(2 * (c2s * As - (bs - c2s) ^ 2) + (3 * (a + b) - 1) * (2 * c2s * Bs - a ^ 2) +
          4 * v * c2s * Cs) * s ^ 2 +
        -(2 * (c2p * Ap - (bp - c2p) ^ 2) + (3 * (a + b) - 1) * (2 * c2p * Bp) +
          4 * v * c2p * Cp) * p ^ 2 +
        -(2 * (c2r * As + c2s * Ar - 2 * (br - c2r) * (bs - c2s)) + (3 * (a + b) - 1) *
          (2 * (c2r * Bs + c2s * Br) - 2 * (a + b) * a) + 4 * v * (c2r * Cs + c2s * Cr)) * (r * s) +
        -(2 * (c2r * Ap + c2p * Ar - 2 * (br - c2r) * (bp - c2p)) + (3 * (a + b) - 1) *
          (2 * (c2r * Bp + c2p * Br)) + 4 * v * (c2r * Cp + c2p * Cr)) * (p * r) +
        -(2 * (c2s * Ap + c2p * As - 2 * (bs - c2s) * (bp - c2p)) + (3 * (a + b) - 1) *
          (2 * (c2s * Bp + c2p * Bs)) + 4 * v * (c2s * Cp + c2p * Cs)) * (p * s) := by ring

private lemma sos_quad_decomp_ge (a b w v r s p : ℝ) :
    let rb2 := r; let rd2 := r + s; let bd2 := r + s + p
    let c2 := a ^ 2 * rb2 + b ^ 2 * rd2 + a * b * bd2; let L := a * rb2 + b * rd2
    let bdc := L + (a + b) * bd2 / 2; let dc2 := a ^ 2 * rb2 - a * w * bd2 + w ^ 2 * rd2
    let c2r := a ^ 2 + b ^ 2 + a * b; let c2s := b ^ 2 + a * b; let c2p := a * b
    let br := 3 * (a + b) / 2; let bs := (a + 3 * b) / 2; let bp := (a + b) / 2
    let Ar := 3 - 4 * br + 4 * c2r; let As := 2 - 4 * bs + 4 * c2s; let Ap := 1 - 4 * bp + 4 * c2p
    let Br := 2 - a - b; let Bs := 1 - a - b; let Bp := -(a + b)
    let Cr := 4 * (a ^ 2 - a * w + w ^ 2) - c2r; let Cs := 4 * (w ^ 2 - a * w) - c2s
    let Cp := 4 * -(a * w) - c2p;
    -(2 * (c2 * (rb2 + rd2 + bd2 - 4 * bdc + 4 * c2) - (bdc - c2) ^ 2) +
        (3 * (a + b) - 1) * (2 * c2 * (rb2 + rd2 - (a + b) * bd2) - L ^ 2) +
        4 * v * c2 * (4 * dc2 - c2)) =
      -(2 * (c2r * Ar - (br - c2r) ^ 2) + (3 * (a + b) - 1) * (2 * c2r * Br - (a + b) ^ 2) +
          4 * v * c2r * Cr) * r ^ 2 +
        -(2 * (c2s * As - (bs - c2s) ^ 2) + (3 * (a + b) - 1) * (2 * c2s * Bs - b ^ 2) +
          4 * v * c2s * Cs) * s ^ 2 +
        -(2 * (c2p * Ap - (bp - c2p) ^ 2) + (3 * (a + b) - 1) * (2 * c2p * Bp) +
          4 * v * c2p * Cp) * p ^ 2 +
        -(2 * (c2r * As + c2s * Ar - 2 * (br - c2r) * (bs - c2s)) + (3 * (a + b) - 1) *
          (2 * (c2r * Bs + c2s * Br) - 2 * (a + b) * b) + 4 * v * (c2r * Cs + c2s * Cr)) * (r * s) +
        -(2 * (c2r * Ap + c2p * Ar - 2 * (br - c2r) * (bp - c2p)) + (3 * (a + b) - 1) *
          (2 * (c2r * Bp + c2p * Br)) + 4 * v * (c2r * Cp + c2p * Cr)) * (p * r) +
        -(2 * (c2s * Ap + c2p * As - 2 * (bs - c2s) * (bp - c2p)) + (3 * (a + b) - 1) *
          (2 * (c2s * Bp + c2p * Bs)) + 4 * v * (c2s * Cp + c2p * Cs)) * (p * s) := by ring

private lemma sos_quad_nonneg {r s p Krr Kss Kpp Krs Kpr Kps crr css cpp crs cpr cps P : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hp : 0 ≤ p) (hrr : 0 ≤ crr) (hss : 0 ≤ css) (hpp : 0 ≤ cpp)
    (hrs : 0 ≤ crs) (hpr : 0 ≤ cpr) (hps : 0 ≤ cps) (hKrr : Krr = crr) (hKss : Kss = css)
    (hKpp : Kpp = cpp) (hKrs : Krs = crs) (hKpr : Kpr = cpr) (hKps : Kps = cps)
    (hP : P = Krr * r ^ 2 + Kss * s ^ 2 + Kpp * p ^ 2 + Krs * (r * s) +
      Kpr * (p * r) + Kps * (p * s)) : 0 ≤ P := by
  rw [hP, hKrr, hKss, hKpp, hKrs, hKpr, hKps]; positivity

private lemma sos_poly_subcase2 {u v w rb2 rd2 bd2 : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : 2 * (u + v + w) = 1)
    (hrb : 0 ≤ rb2) (hrd : 0 ≤ rd2) (hbd_b : rb2 ≤ bd2) (hbd_d : rd2 ≤ bd2) :
    let α := 2 * u + v + w; let β := 2 * u + 2 * v + w
    let c2 := α ^ 2 * rb2 + β ^ 2 * rd2 + α * β * bd2
    let bdc := α * rb2 + β * rd2 + (α + β) * bd2 / 2
    let L := α * rb2 + β * rd2; let dc2 := α ^ 2 * rb2 - α * w * bd2 + w ^ 2 * rd2;
    2 * (c2 * (rb2 + rd2 + bd2 - 4 * bdc + 4 * c2) - (bdc - c2) ^ 2) +
      (3 * (α + β) - 1) * (2 * c2 * (rb2 + rd2 - (α + β) * bd2) - L ^ 2) +
      4 * v * c2 * (4 * dc2 - c2) ≤ 0 := by
  intro α β c2 bdc L dc2
  suffices hP : 0 ≤ -(2 * (c2 * (rb2 + rd2 + bd2 - 4 * bdc + 4 * c2) - (bdc - c2) ^ 2) +
      (3 * (α + β) - 1) * (2 * c2 * (rb2 + rd2 - (α + β) * bd2) - L ^ 2) +
      4 * v * c2 * (4 * dc2 - c2)) by linarith
  obtain ⟨hrr, hpp, hpr⟩ := sos_coeff_common u v w
  rw [hsum] at hrr hpp hpr; simp only [one_pow, mul_one, one_mul] at hrr hpp hpr
  rcases le_or_gt rd2 rb2 with hord | hord
  · obtain ⟨hss, hrs, hps⟩ := sos_coeff_le u v w
    rw [hsum] at hss hrs hps; simp only [one_pow, mul_one, one_mul] at hss hrs hps
    have hdec := sos_quad_decomp_le α β w v rd2 (rb2 - rd2) (bd2 - rb2); dsimp only at hdec
    rw [show rd2 + (rb2 - rd2) = rb2 by ring, show rb2 + (bd2 - rb2) = bd2 by ring] at hdec
    exact sos_quad_nonneg hrd (sub_nonneg.mpr hord) (sub_nonneg.mpr hbd_b) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      hrr hss hpp hrs hpr hps hdec
  · obtain ⟨hss, hrs, hps⟩ := sos_coeff_ge u v w
    rw [hsum] at hss hrs hps; simp only [one_pow, mul_one, one_mul] at hss hrs hps
    have hdec := sos_quad_decomp_ge α β w v rb2 (rd2 - rb2) (bd2 - rd2); dsimp only at hdec
    rw [show rb2 + (rd2 - rb2) = rd2 by ring, show rd2 + (bd2 - rd2) = bd2 by ring] at hdec
    exact sos_quad_nonneg hrb (sub_nonneg.mpr hord.le) (sub_nonneg.mpr hbd_d) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      hrr hss hpp hrs hpr hps hdec

private lemma no_min_ray_K6 {b d c x : EuclideanSpace ℝ (Fin 2)} {α β w bdc : ℝ}
    (hw : w = 1 - β) (hc_pos : 0 < ‖c‖) (hbdc_ge : ‖c‖ ^ 2 ≤ bdc)
    (hbdc_val : bdc = α * ‖b‖ ^ 2 + β * ‖d‖ ^ 2 + (α + β) * (2 * inner ℝ b d) / 2)
    (hxb : ‖x - b‖ < ‖b - c‖) (hxd : ‖x - d‖ < ‖d - c‖)
    (hxg_c : 2 * inner ℝ x c ≤ ‖c‖ ^ 2) (hbd_dot : inner ℝ (b + d) c = bdc)
    (hc_eq : ‖c‖ ^ 2 = α ^ 2 * ‖b‖ ^ 2 + β ^ 2 * ‖d‖ ^ 2 + α * β * (2 * inner ℝ b d))
    (hdc_eq : ‖d - c‖ ^ 2 = α ^ 2 * ‖b‖ ^ 2 - α * w * (2 * inner ℝ b d) + w ^ 2 * ‖d‖ ^ 2)
    (hbc_eq :
      ‖b - c‖ ^ 2 = (1 - α) ^ 2 * ‖b‖ ^ 2 - (1 - α) * β * (2 * inner ℝ b d) + β ^ 2 * ‖d‖ ^ 2) :
    0 < ‖c‖ ^ 2 * (‖b‖ ^ 2 + ‖d‖ ^ 2 + 2 * inner ℝ b d - 4 * bdc + 4 * ‖c‖ ^ 2) -
      (bdc - ‖c‖ ^ 2) ^ 2 := by
  have hc2_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos hc_pos
  let t := (bdc - ‖c‖ ^ 2) / ‖c‖ ^ 2; have ht_nn : 0 ≤ t := div_nonneg (by linarith) hc2_pos.le
  have hE1 : ‖x - b‖ ^ 2 < ‖b - c‖ ^ 2 := pow_lt_pow_left₀ hxb (norm_nonneg _) (by decide : 2 ≠ 0)
  have hE2 : ‖x - d‖ ^ 2 < ‖d - c‖ ^ 2 := pow_lt_pow_left₀ hxd (norm_nonneg _) (by decide : 2 ≠ 0)
  have hsq_nn : 0 ≤ ‖b + d - t • c - (2 : ℝ) • x‖ ^ 2 := sq_nonneg _
  have hexp : ‖b + d - t • c - (2 : ℝ) • x‖ ^ 2 =
      4 * ‖x‖ ^ 2 - 4 * inner ℝ x (b + d - t • c) + ‖b + d - t • c‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (b + d - t • c) x]; ring
  have hdot_bd : inner ℝ x (b + d - t • c) = inner ℝ x b + inner ℝ x d - t * inner ℝ x c := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right]
  have hnorm_bdt : ‖b + d - t • c‖ ^ 2 =
      ‖b‖ ^ 2 + ‖d‖ ^ 2 + 2 * inner ℝ b d - 2 * t * bdc + t ^ 2 * ‖c‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, hbd_dot]; ring
  have hK6_neg : 0 < ‖b - c‖ ^ 2 + ‖d - c‖ ^ 2 - ‖b‖ ^ 2 - ‖d‖ ^ 2 +
      (‖b + d - t • c‖ ^ 2 / 2 + t * ‖c‖ ^ 2) := by
    rw [norm_sub_sq_real x b] at hE1; rw [norm_sub_sq_real x d] at hE2
    nlinarith [mul_nonneg ht_nn (by linarith : 0 ≤ ‖c‖ ^ 2 - 2 * inner ℝ x c)]
  have hid_t : ‖c‖ ^ 2 * (‖b - c‖ ^ 2 + ‖d - c‖ ^ 2 - ‖b‖ ^ 2 - ‖d‖ ^ 2 +
        (‖b + d - t • c‖ ^ 2 / 2 + t * ‖c‖ ^ 2)) =
      (‖c‖ ^ 2 * (‖b‖ ^ 2 + ‖d‖ ^ 2 + 2 * inner ℝ b d - 4 * bdc + 4 * ‖c‖ ^ 2) -
        (bdc - ‖c‖ ^ 2) ^ 2) / 2 := by
    rw [hnorm_bdt]; dsimp only [t]; field_simp [hc2_pos.ne']
    rw [hbc_eq, hdc_eq, hc_eq, hw, hbdc_val]; ring
  linarith [mul_pos hc2_pos hK6_neg]

private lemma no_min_ray_K7 {b d c x : EuclideanSpace ℝ (Fin 2)} {α β w L : ℝ}
    (hc : c = α • b + β • d) (hw : w = 1 - β)
    (hc_pos : 0 < ‖c‖) (h2c2_ge : L ≤ 2 * ‖c‖ ^ 2) (hL_eq : L = α * ‖b‖ ^ 2 + β * ‖d‖ ^ 2)
    (hxc1 : ‖x - c‖ < ‖b - c‖) (hxc2 : ‖x - c‖ < ‖d - c‖)
    (hxg_b : 2 * inner ℝ x b ≤ ‖b‖ ^ 2) (hxg_d : 2 * inner ℝ x d ≤ ‖d‖ ^ 2)
    (hc_eq : ‖c‖ ^ 2 = α ^ 2 * ‖b‖ ^ 2 + β ^ 2 * ‖d‖ ^ 2 + α * β * (2 * inner ℝ b d))
    (hdc_eq : ‖d - c‖ ^ 2 = α ^ 2 * ‖b‖ ^ 2 - α * w * (2 * inner ℝ b d) + w ^ 2 * ‖d‖ ^ 2)
    (hbc_eq :
      ‖b - c‖ ^ 2 = (1 - α) ^ 2 * ‖b‖ ^ 2 - (1 - α) * β * (2 * inner ℝ b d) + β ^ 2 * ‖d‖ ^ 2)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 < 2 * ‖c‖ ^ 2 * (‖b‖ ^ 2 + ‖d‖ ^ 2 - (α + β) * (2 * inner ℝ b d)) - L ^ 2 := by
  have hc2_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos hc_pos
  let s := (2 * ‖c‖ ^ 2 - L) / ‖c‖ ^ 2; have hs_nn : 0 ≤ s := div_nonneg (by linarith) hc2_pos.le
  have hE3 : ‖x - c‖ ^ 2 < ‖b - c‖ ^ 2 := pow_lt_pow_left₀ hxc1 (norm_nonneg _) (by decide : 2 ≠ 0)
  have hE4 : ‖x - c‖ ^ 2 < ‖d - c‖ ^ 2 := pow_lt_pow_left₀ hxc2 (norm_nonneg _) (by decide : 2 ≠ 0)
  have hsq_nn : 0 ≤ ‖(2 - s) • c - (2 : ℝ) • x‖ ^ 2 := sq_nonneg _
  have hexp : ‖(2 - s) • c - (2 : ℝ) • x‖ ^ 2 =
      4 * ‖x‖ ^ 2 - 4 * (2 - s) * inner ℝ x c + (2 - s) ^ 2 * ‖c‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, real_inner_comm c x]
    ring
  have hxc_sub : 2 * inner ℝ x c = α * (2 * inner ℝ x b) + β * (2 * inner ℝ x d) := by
    rw [hc, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hL_ge : 0 ≤ L - 2 * inner ℝ x c := by
    rw [hL_eq, hxc_sub]
    nlinarith [mul_le_mul_of_nonneg_left hxg_b hα, mul_le_mul_of_nonneg_left hxg_d hβ]
  have hK7_pos : ((2 - s) ^ 2 / 2 - 2) * ‖c‖ ^ 2 + ‖b - c‖ ^ 2 + ‖d - c‖ ^ 2 + s * L > 0 := by
    rw [norm_sub_sq_real x c] at hE3 hE4; nlinarith [mul_nonneg hs_nn hL_ge]
  have hid_s : 2 * ‖c‖ ^ 2 * (((2 - s) ^ 2 / 2 - 2) * ‖c‖ ^ 2 + ‖b - c‖ ^ 2 + ‖d - c‖ ^ 2 +
      s * L) = 2 * ‖c‖ ^ 2 * (‖b‖ ^ 2 + ‖d‖ ^ 2 - (α + β) * (2 * inner ℝ b d)) - L ^ 2 := by
    dsimp only [s]; field_simp [hc2_pos.ne']
    rw [show ‖c‖ ^ 4 = (‖c‖ ^ 2) ^ 2 by ring, hbc_eq, hdc_eq, hc_eq, hw, hL_eq]; ring
  linarith [mul_pos (by positivity : 0 < 2 * ‖c‖ ^ 2) hK7_pos]

private lemma no_min_ray_ordered {b d c x : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hsum : 1 < α + β) (hc : c = α • b + β • d)
    (hx_b : ‖x‖ ≤ ‖x - b‖) (hx_d : ‖x‖ ≤ ‖x - d‖) (hx_c : ‖x‖ ≤ ‖x - c‖)
    (hbd_b : ‖b - d‖ ≤ ‖b‖) (hbd_d : ‖b - d‖ ≤ ‖d‖)
    (hxb : ‖x - b‖ < ‖b - c‖) (hxc1 : ‖x - c‖ < ‖b - c‖)
    (hxd : ‖x - d‖ < ‖d - c‖) (hxc2 : ‖x - c‖ < ‖d - c‖) : False := by
  have h1 : ‖b‖ ^ 2 ≤ 2 * inner ℝ b d := inner_ge_half_sq_of_sub_le hbd_d
  have h2 : ‖d‖ ^ 2 ≤ 2 * inner ℝ b d := by
    rw [real_inner_comm]; exact inner_ge_half_sq_of_sub_le (by rwa [norm_sub_rev])
  have hβ : 0 < β := hα.trans_le hαβ
  have hc_pos : 0 < ‖c‖ := (norm_nonneg c).lt_of_ne' fun hc0 ↦ by
    have hsq : α ^ 2 * ‖b‖ ^ 2 + α * β * (2 * inner ℝ b d) + β ^ 2 * ‖d‖ ^ 2 = 0 := by
      rw [← norm_linComb_sq, ← hc, hc0]; norm_num
    have hle0 : β ^ 2 * ‖d‖ ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg ‖b‖),
        mul_nonneg (mul_nonneg hα.le hβ.le) ((sq_nonneg ‖b‖).trans h1)]
    have hd0 : ‖d‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_pos_of_pos hβ, sq_nonneg ‖d‖])
    have hlt := hxc2; rw [norm_eq_zero.mp hc0, norm_eq_zero.mp hd0, sub_self, norm_zero] at hlt
    linarith [norm_nonneg (x - 0)]
  have hxb_sq : ∀ {u : EuclideanSpace ℝ (Fin 2)}, ‖x‖ ≤ ‖x - u‖ → 2 * inner ℝ x u ≤ ‖u‖ ^ 2 :=
    fun {u} h ↦ by linarith [pow_le_pow_left₀ (norm_nonneg _) h 2, norm_sub_sq_real x u]
  by_cases hβ1 : 1 ≤ β
  · have hxc_ge : ‖d - c‖ ^ 2 ≤ ‖x - c‖ ^ 2 := by
      have hxc_sub : 2 * inner ℝ x c = α * (2 * inner ℝ x b) + β * (2 * inner ℝ x d) := by
        rw [hc, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
      have hdc_sub : 2 * inner ℝ d c = α * (2 * inner ℝ b d) + 2 * β * ‖d‖ ^ 2 := by
        rw [hc, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm d b, real_inner_self_eq_norm_sq]; ring
      rw [norm_sub_sq_real x c, norm_sub_sq_real d c]
      nlinarith [sq_nonneg ‖x‖, hxb_sq hx_b, hxb_sq hx_d, hxb_sq hx_c]
    linarith [pow_lt_pow_left₀ hxc2 (norm_nonneg _) (by decide : 2 ≠ 0)]
  push Not at hβ1
  have htri : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ ‖x - u‖ + ‖x‖ :=
    fun u ↦ by simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub u x 0
  have h_ac : ‖c‖ ^ 2 < 4 * ‖d - c‖ ^ 2 := by
    nlinarith [norm_nonneg c, norm_nonneg (d - c), (by linarith [htri c] : ‖c‖ < 2 * ‖d - c‖)]
  have h_ab : ‖d‖ ^ 2 < 4 * ‖d - c‖ ^ 2 := by
    nlinarith [norm_nonneg d, norm_nonneg (d - c), (by linarith [htri d] : ‖d‖ < 2 * ‖d - c‖)]
  by_cases hα_half : α ≤ 1 / 2
  · exact no_min_ray_subcase1 hα hα_half hβ1 hsum hc hbd_b hbd_d h_ac h_ab
  push Not at hα_half
  let u := α - 1 / 2; let v := β - α; let w := 1 - β
  have hu : 0 ≤ u := sub_nonneg.mpr hα_half.le; have hv : 0 ≤ v := sub_nonneg.mpr hαβ
  have hw : 0 ≤ w := sub_nonneg.mpr hβ1.le
  let bdc := α * ‖b‖ ^ 2 + β * ‖d‖ ^ 2 + (α + β) * (2 * inner ℝ b d) / 2
  let L := α * ‖b‖ ^ 2 + β * ‖d‖ ^ 2
  have hc_eq : ‖c‖ ^ 2 = α ^ 2 * ‖b‖ ^ 2 + β ^ 2 * ‖d‖ ^ 2 + α * β * (2 * inner ℝ b d) := by
    rw [hc, norm_linComb_sq]; ring
  have hdc_eq : ‖d - c‖ ^ 2 = α ^ 2 * ‖b‖ ^ 2 - α * w * (2 * inner ℝ b d) + w ^ 2 * ‖d‖ ^ 2 := by
    rw [hc, show d - (α • b + β • d) = (-α) • b + w • d by dsimp [w]; module, norm_linComb_sq]; ring
  have hbc_eq :
      ‖b - c‖ ^ 2 = (1 - α) ^ 2 * ‖b‖ ^ 2 - (1 - α) * β * (2 * inner ℝ b d) + β ^ 2 * ‖d‖ ^ 2 := by
    rw [hc, show b - (α • b + β • d) = (1 - α) • b + (-β) • d by module, norm_linComb_sq]; ring
  have hbd_dot : inner ℝ (b + d) c = bdc := by
    simp only [hc, inner_add_left, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, bdc]; rw [real_inner_comm d b]; ring
  have hbdc_ge : ‖c‖ ^ 2 ≤ bdc := by
    dsimp only [w] at hw; rw [hc_eq]; dsimp [bdc]
    linarith [mul_nonneg (mul_nonneg hα.le (by linarith : 0 ≤ 1 - α)) (sq_nonneg ‖b‖),
      mul_nonneg (mul_nonneg hβ.le hw) (sq_nonneg ‖d‖), mul_nonneg (add_nonneg
        (mul_nonneg hα.le hw) (mul_nonneg hβ.le (by linarith : 0 ≤ 1 - α)))
        ((sq_nonneg ‖b‖).trans h1)]
  have h2c2_ge : L ≤ 2 * ‖c‖ ^ 2 := by
    rw [hc_eq]; dsimp [L]
    linarith [mul_nonneg (mul_nonneg hα.le (by linarith : 0 ≤ 2 * α + β - 1)) (sq_nonneg ‖b‖),
      mul_nonneg (mul_nonneg hβ.le (by linarith : 0 ≤ 2 * β + α - 1)) (sq_nonneg ‖d‖),
      mul_nonneg (mul_nonneg hα.le hβ.le) (sub_nonneg.mpr h1),
      mul_nonneg (mul_nonneg hα.le hβ.le) (sub_nonneg.mpr h2)]
  have hK6 := no_min_ray_K6 rfl hc_pos hbdc_ge rfl hxb hxd (hxb_sq hx_c) hbd_dot hc_eq hdc_eq hbc_eq
  have hK7 := no_min_ray_K7 hc rfl hc_pos h2c2_ge rfl hxc1 hxc2 (hxb_sq hx_b) (hxb_sq hx_d)
    hc_eq hdc_eq hbc_eq hα.le hβ.le
  have hsos := sos_poly_subcase2 hu hv hw (by dsimp [u, v, w]; ring)
    (sq_nonneg ‖b‖) (sq_nonneg ‖d‖) h1 h2
  dsimp only [bdc, L] at hK6 hK7 hsos
  rw [show 2 * u + v + w = α by dsimp [u, v, w]; ring,
    show 2 * u + 2 * v + w = β by dsimp [u, v, w]; ring, ← hc_eq, ← hdc_eq] at hsos
  linarith [hK6, mul_pos (by linarith : 0 < 3 * (α + β) - 1) hK7,
    mul_nonneg (by positivity : 0 ≤ 4 * v * ‖c‖ ^ 2) (by linarith : 0 ≤ 4 * ‖d - c‖ ^ 2 - ‖c‖ ^ 2)]

private lemma no_min_ray_core {b d c x : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsum : 1 < α + β) (hc : c = α • b + β • d)
    (hx_b : ‖x‖ ≤ ‖x - b‖) (hx_d : ‖x‖ ≤ ‖x - d‖) (hx_c : ‖x‖ ≤ ‖x - c‖)
    (hbd_b : ‖b - d‖ ≤ ‖b‖) (hbd_d : ‖b - d‖ ≤ ‖d‖)
    (hxb : ‖x - b‖ < ‖b - c‖) (hxc1 : ‖x - c‖ < ‖b - c‖)
    (hxd : ‖x - d‖ < ‖d - c‖) (hxc2 : ‖x - c‖ < ‖d - c‖) : False := by
  rcases le_total α β with hle | hle
  · exact no_min_ray_ordered hα hle hsum hc hx_b hx_d hx_c hbd_b hbd_d hxb hxc1 hxd hxc2
  · exact no_min_ray_ordered hβ hle (by linarith) (by rw [hc, add_comm])
      hx_d hx_b hx_c (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) hxd hxc2 hxb hxc1

private lemma no_min_ray_with_short_diag {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (ho1 : 0 < orient2D A B C) (ho2 : 0 < orient2D B C D)
    (ho3 : 0 < orient2D C D A) (ho4 : 0 < orient2D D A B)
    (hminB : ‖X - A‖ ≤ ‖X - B‖) (hminC : ‖X - A‖ ≤ ‖X - C‖) (hminD : ‖X - A‖ ≤ ‖X - D‖)
    (hbd1 : ‖B - D‖ ≤ ‖A - B‖) (hbd2 : ‖B - D‖ ≤ ‖A - D‖)
    (hxb : ‖X - B‖ < ‖B - C‖) (hxc1 : ‖X - C‖ < ‖B - C‖)
    (hxd : ‖X - D‖ < ‖C - D‖) (hxc2 : ‖X - C‖ < ‖C - D‖) : False := by
  have hΔ : 0 < orient2D A B D := by rw [← orient2D_cyclic]; exact ho4
  have ho_acd : 0 < orient2D A C D := by rw [orient2D_cyclic]; exact ho3
  let α := orient2D A C D / orient2D A B D; let β := orient2D A B C / orient2D A B D
  have hsum : 1 < α + β := by
    have htri := orient2D_sum_triangle B C D A
    rw [← orient2D_cyclic A B C, ← orient2D_cyclic A C D] at htri
    have h2 : orient2D D B A = -orient2D A B D := by rw [orient2D_cyclic, orient2D_swap_ab]
    dsimp [α, β]; rw [← add_div, lt_div_iff₀ hΔ]; linarith
  have hc : C - A = α • (B - A) + β • (D - A) := by
    rw [PiLp.ext_iff, Fin.forall_fin_two]; constructor <;> (
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, α, β]
      field_simp [hΔ.ne']; simp only [orient2D_def]; ring)
  refine no_min_ray_core (x := X - A) (div_pos ho_acd hΔ) (div_pos ho1 hΔ) hsum hc
    (by simpa [sub_sub_sub_cancel_right] using hminB)
    (by simpa [sub_sub_sub_cancel_right] using hminD)
    (by simpa [sub_sub_sub_cancel_right] using hminC)
    (by simpa [sub_sub_sub_cancel_right, norm_sub_rev A B] using hbd1)
    (by simpa [sub_sub_sub_cancel_right, norm_sub_rev A D] using hbd2)
    (by simpa [sub_sub_sub_cancel_right] using hxb) (by simpa [sub_sub_sub_cancel_right] using hxc1)
    (by simpa [sub_sub_sub_cancel_right, norm_sub_rev D C] using hxd)
    (by simpa [sub_sub_sub_cancel_right, norm_sub_rev D C] using hxc2)

private lemma dist_le_of_S_mul_le_max {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) (ia ja ib jb : Fin 5) (ha : ia ≠ ja) (hb : ib ≠ jb)
    {Sx Sy : ℝ} (hSy : 0 < Sy) (hxy : Sy ≤ Sx) (hSa : 1 / ‖p ia - p ja‖ ^ 3 - z < 0)
    (hmul : (1 / ‖p ia - p ja‖ ^ 3 - z) * Sy ≤ Sx * (1 / ‖p ib - p jb‖ ^ 3 - z)) :
    ‖p ib - p jb‖ ≤ ‖p ia - p ja‖ := by
  refine (S_le_iff (z := z) (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne ha)))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne hb)))).mp ?_
  by_contra hlt; push Not at hlt
  nlinarith [mul_le_mul_of_nonpos_right hxy hSa.le, mul_lt_mul_of_pos_left hlt (hSy.trans_le hxy)]

private lemma case2_kla_rel {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hkla : IsKLAPlanarFive p z)
    (hq : 0 < orient2D (p 0) (p 1) (p 2) ∧ 0 < orient2D (p 1) (p 2) (p 3) ∧
      0 < orient2D (p 2) (p 3) (p 0) ∧ 0 < orient2D (p 3) (p 0) (p 1))
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j))
    (h4a : p 4 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4b : p 4 ∈ convexHull ℝ ({p 3, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 2)))) :
    let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z;
    (S 0 2 * S 1 4 > S 0 4 * S 1 2) ∧ (S 0 2 * S 3 4 > S 0 4 * S 2 3) ∧
    (S 0 3 * S 1 4 < S 0 4 * S 1 3) ∧ (S 0 1 * S 3 4 < S 0 4 * S 1 3) ∧
    (S 1 3 * S 2 4 > S 1 4 * S 2 3) ∧ (S 1 2 * S 3 4 ≤ S 1 3 * S 2 4) ∧
    (S 0 1 * S 2 4 < S 0 2 * S 1 4) ∧ (S 0 2 * S 3 4 ≥ S 0 3 * S 2 4) := by
  intro S; obtain ⟨_, ho124, ho034, ho234⟩ := case2_orientations hp_ne hq h4a h4b
  have ho014 : 0 ≤ orient2D (p 0) (p 1) (p 4) :=
    ((mem_convexHull_triple_iff_orient2D_nonneg hq.2.2.2).mp h4b).1
  have ho023 : 0 < orient2D (p 0) (p 2) (p 3) := by rw [orient2D_cyclic]; exact hq.2.2.1
  have hS : ∀ x y, S x y = S y x := fun x y ↦ by dsimp [S]; rw [norm_sub_rev]
  have kla_nn : ∀ e a b c d : Fin 5, [e, a, b, c, d].Nodup → orient2D (p e) (p a) (p b) ≠ 0 →
      0 ≤ orient2D (p e) (p a) (p b) * orient2D (p e) (p c) (p d) →
      S a c * S b d ≤ S a d * S b c := fun e a b c d hnd ho1 hp ↦ by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h := hkla hnd.1.1 hnd.1.2.1 hnd.1.2.2.1 hnd.1.2.2.2 hnd.2.1.1 hnd.2.1.2.1
      hnd.2.1.2.2 hnd.2.2.1.1 hnd.2.2.1.2 hnd.2.2.2.1
    by_cases ho2 : orient2D (p e) (p c) (p d) = 0
    · linarith [h.2.1 ho1 ho2]
    · have := lt_of_le_of_ne hp (mul_ne_zero ho1 ho2).symm
      by_contra hgt; push Not at hgt; nlinarith [h.1 ho1 ho2]
  have kla_pos : ∀ e a b c d : Fin 5, [e, a, b, c, d].Nodup →
      0 < orient2D (p e) (p a) (p b) * orient2D (p e) (p c) (p d) →
      S a c * S b d < S a d * S b c := fun e a b c d hnd hp ↦ by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h := (hkla hnd.1.1 hnd.1.2.1 hnd.1.2.2.1 hnd.1.2.2.2 hnd.2.1.1 hnd.2.1.2.1
      hnd.2.1.2.2 hnd.2.2.1.1 hnd.2.2.1.2 hnd.2.2.2.1).1
      (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne')
    by_contra hge; push Not at hge; nlinarith
  have kla_neg : ∀ e a b c d : Fin 5, [e, a, b, c, d].Nodup →
      orient2D (p e) (p a) (p b) * orient2D (p e) (p c) (p d) < 0 →
      S a d * S b c < S a c * S b d := fun e a b c d hnd hp ↦ by
    have hnd' : [e, a, b, d, c].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢; tauto
    linarith [kla_pos e a b d c hnd' (by rw [orient2D_swap_bc (p e) (p c) (p d)]; linarith)]
  have h1 := kla_neg 3 0 1 2 4 (by decide)
    (mul_neg_of_pos_of_neg hq.2.2.2 (by rw [orient2D_swap_ab]; linarith))
  have h2 := kla_neg 1 0 3 2 4 (by decide)
    (mul_neg_of_neg_of_pos (by rw [orient2D_swap_ab, ← orient2D_cyclic]; linarith) ho124)
  have h5 := kla_pos 2 0 1 3 4 (by decide) (mul_pos (by rw [orient2D_cyclic]; exact hq.1) ho234)
  have h6 := kla_pos 2 0 3 1 4 (by decide) (mul_pos_of_neg_of_neg
    (by rw [orient2D_swap_ab, orient2D_cyclic]; linarith) (by rw [orient2D_swap_ab]; linarith))
  have h9 := kla_neg 0 1 2 3 4 (by decide) (mul_neg_of_pos_of_neg hq.1 ho034)
  have h10 := kla_nn 0 2 3 1 4 (by decide) ho023.ne' (mul_nonneg ho023.le ho014)
  have h11 := kla_pos 3 0 4 1 2 (by decide)
    (mul_pos (by rw [orient2D_swap_ab]; linarith) (by rw [orient2D_cyclic]; exact hq.2.1))
  have h12 := kla_nn 1 2 3 4 0 (by decide) hq.2.1.ne'
    (mul_nonneg hq.2.1.le (by rw [orient2D_swap_bc, orient2D_swap_ab]; linarith))
  rw [hS 3 2] at h2; rw [hS 3 1] at h6 h10; rw [hS 2 1] at h10
  rw [hS 4 2, hS 4 1] at h11; rw [hS 3 0, hS 2 0] at h12
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma case2_elim_all_rays_pos
    {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) (hkla : IsKLAPlanarFive p z)
    (hq : 0 < orient2D (p 0) (p 1) (p 2) ∧ 0 < orient2D (p 1) (p 2) (p 3) ∧
      0 < orient2D (p 2) (p 3) (p 0) ∧ 0 < orient2D (p 3) (p 0) (p 1))
    (h4a : p 4 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4b : p 4 ∈ convexHull ℝ ({p 3, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 2))))
    (hs01 : 1 / ‖p 0 - p 1‖ ^ 3 - z < 0) (hs12 : 1 / ‖p 1 - p 2‖ ^ 3 - z < 0)
    (hs23 : 1 / ‖p 2 - p 3‖ ^ 3 - z < 0) (hs03 : 1 / ‖p 0 - p 3‖ ^ 3 - z < 0)
    (hs04 : 0 < 1 / ‖p 0 - p 4‖ ^ 3 - z) (hs14 : 0 < 1 / ‖p 1 - p 4‖ ^ 3 - z)
    (hs24 : 0 < 1 / ‖p 2 - p 4‖ ^ 3 - z) (hs34 : 0 < 1 / ‖p 3 - p 4‖ ^ 3 - z) : False := by
  obtain ⟨h1, h2, h5, h6, h9, h10, h11, h12⟩ := case2_kla_rel hkla hq hp_ne h4a h4b
  dsimp only at h1 h2 h5 h6 h9 h10 h11 h12
  let S : Fin 5 → Fin 5 → ℝ := fun i j ↦ 1 / ‖p i - p j‖ ^ 3 - z
  have hS : ∀ x y, S x y = S y x := fun x y ↦ by dsimp [S]; rw [norm_sub_rev]
  have hstep : ∀ A B C D : Fin 5, ([A, B, C, D, 4] : List (Fin 5)).Nodup →
      0 < orient2D (p A) (p B) (p C) → 0 < orient2D (p B) (p C) (p D) →
      0 < orient2D (p C) (p D) (p A) → 0 < orient2D (p D) (p A) (p B) →
      S B 4 ≤ S A 4 → S C 4 ≤ S A 4 → S D 4 ≤ S A 4 → S A B < 0 → S B C < 0 → S C D < 0 →
      S A D < 0 → 0 < S B 4 → 0 < S C 4 → 0 < S D 4 →
      S A B * S D 4 ≤ S A 4 * S B D → S A D * S B 4 ≤ S A 4 * S B D → False := by
    intro A B C D hnd ho1 ho2 ho3 ho4 hmB hmC hmD hsAB hsBC hsCD hsAD hsB4 hsC4 hsD4 hk1 hk2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hAB, _, hAD, hA4⟩, ⟨hBC, hBD, hB4⟩, ⟨hCD, hC4⟩, hD4, _⟩
    have hrle : ∀ {u v : Fin 5}, u ≠ 4 → v ≠ 4 → S u 4 ≤ S v 4 → ‖p 4 - p v‖ ≤ ‖p 4 - p u‖ :=
      fun hu hv huv ↦ by rw [norm_sub_rev (p 4), norm_sub_rev (p 4)]; exact (S_le_iff (z := z)
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne hu)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne hv)))).mp huv
    have hrlt : ∀ {u v w : Fin 5}, u ≠ v → w ≠ 4 → S u v < 0 → 0 < S w 4 →
        ‖p 4 - p w‖ < ‖p u - p v‖ := fun huv hw ha hb ↦ by rw [norm_sub_rev (p 4)]; exact
      (S_lt_iff (z := z) (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne huv)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne hw)))).mp (ha.trans hb)
    exact no_min_ray_with_short_diag ho1 ho2 ho3 ho4 (hrle hB4 hA4 hmB) (hrle hC4 hA4 hmC)
      (hrle hD4 hA4 hmD) (dist_le_of_S_mul_le_max hp_ne A B B D hAB hBD hsD4 hmD hsAB hk1)
      (dist_le_of_S_mul_le_max hp_ne A D B D hAD hBD hsB4 hmB hsAD hk2) (hrlt hBC hB4 hsBC hsB4)
      (hrlt hBC hC4 hsBC hsC4) (hrlt hCD hD4 hsCD hsD4) (hrlt hCD hC4 hsCD hsC4)
  let f : Fin 4 → ℝ := fun i ↦ S i.castSucc 4
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax : ∀ i : Fin 4, f i ≤ f k := fun i ↦ hk_max i (Finset.mem_univ _)
  fin_cases k
  · exact hstep 0 1 2 3 (by decide) hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 (hmax 1) (hmax 2) (hmax 3)
      hs01 hs12 hs23 hs03 hs14 hs24 hs34 h6.le h5.le
  · exact hstep 1 2 3 0 (by decide) hq.2.1 hq.2.2.1 hq.2.2.2 hq.1 (hmax 2) (hmax 3) (hmax 0)
      hs12 hs23 (by rw [hS 3 0]; exact hs03) (by rw [hS 1 0]; exact hs01) hs24 hs34 hs04
      (by rw [hS 2 0]; linarith [h1]) (by rw [hS 1 0, hS 2 0]; linarith [h11])
  · exact hstep 2 3 0 1 (by decide) hq.2.2.1 hq.2.2.2 hq.1 hq.2.1 (hmax 3) (hmax 0) (hmax 1)
      hs23 (by rw [hS 3 0]; exact hs03) hs01 (by rw [hS 2 1]; exact hs12) hs34 hs04 hs14
      (by rw [hS 3 1]; linarith [h9]) (by rw [hS 2 1, hS 3 1]; linarith [h10])
  · exact hstep 3 0 1 2 (by decide) hq.2.2.2 hq.1 hq.2.1 hq.2.2.1 (hmax 0) (hmax 1) (hmax 2)
      (by rw [hS 3 0]; exact hs03) hs01 hs12 (by rw [hS 3 2]; exact hs23) hs04 hs14 hs24
      (by rw [hS 3 0]; linarith [h12]) (by rw [hS 3 2]; linarith [h2])

private lemma case2_pos_04_24_of_subcase2B
    {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hp_ne : Pairwise (fun i j ↦ p i ≠ p j))
    (hq : 0 < orient2D (p 0) (p 1) (p 2) ∧ 0 < orient2D (p 1) (p 2) (p 3) ∧
      0 < orient2D (p 2) (p 3) (p 0) ∧ 0 < orient2D (p 3) (p 0) (p 1))
    (hs01 : 1 / ‖p 0 - p 1‖ ^ 3 - z < 0) (hs12 : 1 / ‖p 1 - p 2‖ ^ 3 - z < 0)
    (hs23 : 1 / ‖p 2 - p 3‖ ^ 3 - z < 0) (hs03 : 1 / ‖p 0 - p 3‖ ^ 3 - z < 0)
    (hs14 : 0 < 1 / ‖p 1 - p 4‖ ^ 3 - z) (hs34 : 0 < 1 / ‖p 3 - p 4‖ ^ 3 - z)
    (hs02 : 0 < 1 / ‖p 0 - p 2‖ ^ 3 - z) :
    0 < 1 / ‖p 0 - p 4‖ ^ 3 - z ∧ 0 < 1 / ‖p 2 - p 4‖ ^ 3 - z := by
  let α := orient2D (p 3) (p 0) (p 1); let β := orient2D (p 1) (p 2) (p 3)
  let u := orient2D (p 2) (p 3) (p 0); let v := orient2D (p 0) (p 1) (p 2)
  have hαβ : 0 < α + β := add_pos hq.2.2.2 hq.2.1
  have huv_eq : u + v = α + β := by simp only [u, v, α, β, orient2D_def]; ring
  let X := (β / (α + β)) • p 0 + (α / (α + β)) • p 2
  have hX_13 : X = (u / (α + β)) • p 1 + (v / (α + β)) • p 3 := by
    rw [PiLp.ext_iff, Fin.forall_fin_two]; constructor <;> (
      simp only [X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β, u, v, orient2D_def]
      field_simp [hαβ.ne']; ring)
  have hsep : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, ‖p 0 - a‖ < ‖p 0 - b‖ →
      ‖p 2 - a‖ < ‖p 2 - b‖ → ‖p 1 - b‖ < ‖p 1 - a‖ → ‖p 3 - b‖ < ‖p 3 - a‖ → False := by
    intro a b h0 h2 h1 h3; let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - b‖ ^ 2 - ‖x - a‖ ^ 2
    have hf_comb : ∀ {s t : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}, s + t = 1 →
        f (s • x + t • y) = s * f x + t * f y := fun {s t x y} hst ↦ by
      dsimp only [f]; rw [show s = 1 - t by linarith]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hfp : ∀ {x u v : EuclideanSpace ℝ (Fin 2)},
        ‖x - u‖ < ‖x - v‖ → 0 < ‖x - v‖ ^ 2 - ‖x - u‖ ^ 2 := fun {x u v} h ↦ by
      nlinarith [norm_nonneg (x - u), norm_nonneg (x - v)]
    have hfX_pos : 0 < f X := by
      rw [show X = (β / (α + β)) • p 0 + (α / (α + β)) • p 2 from rfl,
        hf_comb (by field_simp [hαβ.ne']; ring)]
      exact add_pos (mul_pos (div_pos hq.2.1 hαβ) (hfp h0))
        (mul_pos (div_pos hq.2.2.2 hαβ) (hfp h2))
    have hfX_neg : f X < 0 := by
      rw [hX_13, hf_comb (by field_simp [hαβ.ne']; linarith [huv_eq])]
      exact add_neg (mul_neg_of_pos_of_neg (div_pos hq.2.2.1 hαβ) (by dsimp [f]; linarith [hfp h1]))
        (mul_neg_of_pos_of_neg (div_pos hq.1 hαβ) (by dsimp [f]; linarith [hfp h3]))
    linarith
  have hlt : ∀ (i j k l : Fin 5), i ≠ j → k ≠ l →
      1 / ‖p i - p j‖ ^ 3 - z < 1 / ‖p k - p l‖ ^ 3 - z → ‖p k - p l‖ < ‖p i - p j‖ :=
    fun _ _ _ _ hij hkl hS ↦ (S_lt_iff (z := z) (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne hij)))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne hkl)))).mp hS
  have hpos : ∀ {i j : Fin 5}, i ≠ j → ‖p i - p i‖ < ‖p i - p j‖ := fun h ↦ by
    rw [sub_self, norm_zero]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (hp_ne h))
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    exact hsep (a := p 2) (b := p 4) (hlt 0 4 0 2 (by decide) (by decide) (hle.trans_lt hs02))
      (hpos (by decide)) (hlt 1 2 1 4 (by decide) (by decide) (hs12.trans hs14))
      (hlt 3 2 3 4 (by decide) (by decide)
        (by rw [norm_sub_rev (p 3) (p 2)]; exact hs23.trans hs34))
  · by_contra hle; push Not at hle
    exact hsep (a := p 0) (b := p 4) (hpos (by decide))
      (hlt 2 4 2 0 (by decide) (by decide)
        (by rw [norm_sub_rev (p 2) (p 0)]; exact hle.trans_lt hs02))
      (hlt 1 0 1 4 (by decide) (by decide)
        (by rw [norm_sub_rev (p 1) (p 0)]; exact hs01.trans hs14))
      (hlt 3 0 3 4 (by decide) (by decide)
        (by rw [norm_sub_rev (p 3) (p 0)]; exact hs03.trans hs34))

private lemma elim_planar_five_case2
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hp : IsCentralConfigWith m p lam) (hkla : IsKLAPlanarFive p (lam / totalMass m))
    (hq : 0 < orient2D (p 0) (p 1) (p 2) ∧ 0 < orient2D (p 1) (p 2) (p 3) ∧
      0 < orient2D (p 2) (p 3) (p 0) ∧ 0 < orient2D (p 3) (p 0) (p 1))
    (h4a : p 4 ∈ convexHull ℝ ({p 0, p 1, p 2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4b : p 4 ∈ convexHull ℝ ({p 3, p 0, p 1} : Set (EuclideanSpace ℝ (Fin 2)))) : False := by
  obtain ⟨hs01, hs12, hs23, hs03, hs14, hs34, hbranch⟩ :=
    reduce_planar_five_case2 hm hp hkla hq h4a h4b
  have hp_ne : Pairwise (fun i j ↦ p i ≠ p j) := fun _ _ h ↦ hp.isCollisionFree.ne h
  rcases hbranch with ⟨hs04, hs24⟩ | ⟨hs02, _⟩
  · exact case2_elim_all_rays_pos hp_ne hkla hq h4a h4b hs01 hs12 hs23 hs03 hs04 hs14 hs24 hs34
  · obtain ⟨hs04, hs24⟩ := case2_pos_04_24_of_subcase2B hp_ne hq hs01 hs12 hs23 hs03 hs14 hs34 hs02
    exact case2_elim_all_rays_pos hp_ne hkla hq h4a h4b hs01 hs12 hs23 hs03 hs04 hs14 hs24 hs34

end Case2Elimination

section PlanarClassification

private abbrev IsClassifiedPlanarFive (p : Fin 5 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ σ : Equiv.Perm (Fin 5),
    (∀ i j k : Fin 5, i < j → j < k → 0 < orient2D (p (σ i)) (p (σ j)) (p (σ k))) ∨
    (0 < orient2D (p (σ 0)) (p (σ 1)) (p (σ 2)) ∧ 0 < orient2D (p (σ 1)) (p (σ 2)) (p (σ 3)) ∧
      0 < orient2D (p (σ 2)) (p (σ 3)) (p (σ 0)) ∧ 0 < orient2D (p (σ 3)) (p (σ 0)) (p (σ 1)) ∧
      p (σ 4) ∈ convexHull ℝ ({p (σ 0), p (σ 1), p (σ 2)} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p (σ 4) ∈ convexHull ℝ ({p (σ 3), p (σ 0), p (σ 1)} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
    (0 < orient2D (p (σ 0)) (p (σ 1)) (p (σ 2)) ∧
      p (σ 3) ∈ convexHull ℝ ({p (σ 0), p (σ 1), p (σ 2)} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p (σ 4) ∈ convexHull ℝ ({p (σ 0), p (σ 1), p (σ 2)} : Set (EuclideanSpace ℝ (Fin 2))))

private lemma mk_perm5 (i0 i1 i2 i3 i4 : Fin 5)
    (p01 : i0 ≠ i1) (p02 : i0 ≠ i2) (p03 : i0 ≠ i3) (p04 : i0 ≠ i4) (p12 : i1 ≠ i2)
    (p13 : i1 ≠ i3) (p14 : i1 ≠ i4) (p23 : i2 ≠ i3) (p24 : i2 ≠ i4) (p34 : i3 ≠ i4) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ k : Fin 5, σ k = ![i0, i1, i2, i3, i4] k := by
  let fn : Fin 5 → Fin 5 := ![i0, i1, i2, i3, i4]
  have hinj : Function.Injective fn := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [fn] at hij <;>
      first | rfl | exact absurd hij.symm ‹_› | exact absurd hij ‹_›
  exact ⟨Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, rfl⟩),
    fun _ ↦ rfl⟩

private lemma ret_case2 {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {i0 i1 i2 i3 i4 : Fin 5}
    (p01 : i0 ≠ i1) (p02 : i0 ≠ i2) (p03 : i0 ≠ i3) (p04 : i0 ≠ i4) (p12 : i1 ≠ i2)
    (p13 : i1 ≠ i3) (p14 : i1 ≠ i4) (p23 : i2 ≠ i3) (p24 : i2 ≠ i4) (p34 : i3 ≠ i4)
    (ha' : 0 < orient2D (p i0) (p i1) (p i2)) (hb' : 0 < orient2D (p i1) (p i2) (p i3))
    (hc' : 0 < orient2D (p i2) (p i3) (p i0)) (hd' : 0 < orient2D (p i3) (p i0) (p i1))
    (h4a' : p i4 ∈ convexHull ℝ ({p i0, p i1, p i2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4b' : p i4 ∈ convexHull ℝ ({p i3, p i0, p i1} : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsClassifiedPlanarFive p := by
  obtain ⟨σ, hσ⟩ := mk_perm5 i0 i1 i2 i3 i4 p01 p02 p03 p04 p12 p13 p14 p23 p24 p34
  exact ⟨σ, Or.inr (Or.inl ⟨by simpa [hσ] using ha', by simpa [hσ] using hb',
    by simpa [hσ] using hc', by simpa [hσ] using hd',
    by simpa [hσ] using h4a', by simpa [hσ] using h4b'⟩)⟩

private lemma ret_case3 {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {i0 i1 i2 i3 i4 : Fin 5}
    (p01 : i0 ≠ i1) (p02 : i0 ≠ i2) (p03 : i0 ≠ i3) (p04 : i0 ≠ i4) (p12 : i1 ≠ i2)
    (p13 : i1 ≠ i3) (p14 : i1 ≠ i4) (p23 : i2 ≠ i3) (p24 : i2 ≠ i4) (p34 : i3 ≠ i4)
    (ho : 0 < orient2D (p i0) (p i1) (p i2))
    (h3 : p i3 ∈ convexHull ℝ ({p i0, p i1, p i2} : Set (EuclideanSpace ℝ (Fin 2))))
    (h4 : p i4 ∈ convexHull ℝ ({p i0, p i1, p i2} : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsClassifiedPlanarFive p := by
  obtain ⟨σ, hσ⟩ := mk_perm5 i0 i1 i2 i3 i4 p01 p02 p03 p04 p12 p13 p14 p23 p24 p34
  exact ⟨σ, Or.inr (Or.inr ⟨by simpa [hσ] using ho,
    by simpa [hσ] using h3, by simpa [hσ] using h4⟩)⟩

private lemma orient2D_seg_left {a x y z : EuclideanSpace ℝ (Fin 2)} {s t : ℝ}
    (hst : s + t = 1) (hseg : s • a + t • y = x) : orient2D a x z = t * orient2D a y z := by
  rw [orient2D_swap_bc, ← hseg, orient2D_comb2 hst, orient2D_self_mid, mul_zero, zero_add,
    orient2D_swap_bc]; ring

private lemma segment_pos_weights {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) {a x y : Fin 5}
    (hax : a ≠ x) (hxy : x ≠ y) (hseg : p x ∈ segment ℝ (p a) (p y)) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ s • p a + t • p y = p x := by
  rcases hseg with ⟨s, t, hs, ht, hst, hx⟩
  refine ⟨s, t, lt_of_le_of_ne hs fun hs0 ↦ hxy (by
    by_contra hne; exact hp_ne hne (by rw [← hx, ← hs0, show t = 1 by linarith]; simp)),
    lt_of_le_of_ne ht fun ht0 ↦ hax (by
    by_contra hne; exact hp_ne hne (by rw [← hx, ← ht0, show s = 1 by linarith]; simp)), hst, hx⟩

private lemma not_three_orient_zero {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hnf : NoFourCollinear p) {a b c d : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : orient2D (p a) (p b) (p c) = 0) (h2 : orient2D (p a) (p b) (p d) = 0)
    (h3 : orient2D (p a) (p c) (p d) = 0) : False := by
  rcases hnf hab hac had hbc hbd hcd with h | h | h | h <;>
    [exact h h1; exact h h2; exact h h3;
      exact h (by simp only [orient2D_def] at h1 h2 h3 ⊢; linear_combination h3 - h2 + h1)]

private lemma sort4_of_total_trans {α : Type*} (R : α → α → Prop)
    (htot : ∀ x y, R x y ∨ R y x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (u0 u1 u2 u3 : α) (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) :
    ∃ b0 b1 b2 b3 : α, b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      R b0 b1 ∧ R b0 b2 ∧ R b0 b3 ∧ R b1 b2 ∧ R b1 b3 ∧ R b2 b3 := by
  obtain ⟨x, y, hxy, Rxy, hx, hy⟩ :
      ∃ x y, x ≠ y ∧ R x y ∧ (x = u0 ∨ x = u1) ∧ (y = u0 ∨ y = u1) := (htot u0 u1).elim
    (fun h ↦ ⟨u0, u1, h01, h, Or.inl rfl, Or.inr rfl⟩)
    (fun h ↦ ⟨u1, u0, h01.symm, h, Or.inr rfl, Or.inl rfl⟩)
  have h2x : u2 ≠ x := hx.elim (· ▸ h02.symm) (· ▸ h12.symm)
  have h2y : u2 ≠ y := hy.elim (· ▸ h02.symm) (· ▸ h12.symm)
  obtain ⟨a, b, c, hab, hac, hbc, Rab, Rac, Rbc, ha, hb, hc⟩ :
      ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ R a b ∧ R a c ∧ R b c ∧
        (a = u0 ∨ a = u1 ∨ a = u2) ∧ (b = u0 ∨ b = u1 ∨ b = u2) ∧ (c = u0 ∨ c = u1 ∨ c = u2) :=
    (htot u2 x).elim (fun h1 ↦ ⟨u2, x, y, h2x, h2y, hxy, h1, htrans _ _ _ h1 Rxy, Rxy, by tauto⟩)
      fun h1 ↦ (htot u2 y).elim (fun h2 ↦ ⟨x, u2, y, h2x.symm, hxy, h2y, h1, Rxy, h2, by tauto⟩)
        fun h2 ↦ ⟨x, y, u2, hxy, h2x.symm, h2y.symm, Rxy, h1, h2, by tauto⟩
  have hu3_of : ∀ v, (v = u0 ∨ v = u1 ∨ v = u2) → u3 ≠ v := fun v hv ↦ by
    rcases hv with rfl | rfl | rfl <;> [exact h03.symm; exact h13.symm; exact h23.symm]
  have hu3a := hu3_of a ha; have hu3b := hu3_of b hb; have hu3c := hu3_of c hc
  rcases htot u3 a with h3a | ha3
  · exact ⟨u3, a, b, c, hu3a, hu3b, hu3c, hab, hac, hbc, h3a, htrans _ _ _ h3a Rab,
      htrans _ _ _ h3a Rac, Rab, Rac, Rbc⟩
  · rcases htot u3 b with h3b | hb3
    · exact ⟨a, u3, b, c, hu3a.symm, hab, hac, hu3b, hu3c, hbc, ha3, Rab, Rac, h3b,
        htrans _ _ _ h3b Rbc, Rbc⟩
    · rcases htot u3 c with h3c | hc3
      · exact ⟨a, b, u3, c, hab, hu3a.symm, hac, hu3b.symm, hbc, hu3c, Rab, ha3, Rac, hb3, Rbc, h3c⟩
      · exact ⟨a, b, c, u3, hab, hac, hu3a.symm, hbc, hu3b.symm, hu3c.symm, Rab, Rac, ha3,
          Rbc, hb3, hc3⟩

private lemma seg_of_upperHalf_orient_zero {a x y : EuclideanSpace ℝ (Fin 2)}
    (hx : 0 < x 1 - a 1 ∨ (x 1 - a 1 = 0 ∧ 0 < x 0 - a 0))
    (hy : 0 < y 1 - a 1 ∨ (y 1 - a 1 = 0 ∧ 0 < y 0 - a 0))
    (hxy : x ≠ y) (ho : orient2D a x y = 0) (hle : ‖x - a‖ ≤ ‖y - a‖) : x ∈ segment ℝ a y := by
  have heq : (x 0 - a 0) * (y 1 - a 1) = (x 1 - a 1) * (y 0 - a 0) := by
    rw [orient2D_def] at ho; linarith
  have hle_sq : (x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2 ≤ (y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) hle 2
  rcases hy with hy1 | ⟨hy1, hy0⟩
  · have hx1 : 0 < x 1 - a 1 := hx.elim id fun h ↦ by
      rw [h.1, zero_mul] at heq; linarith [(mul_eq_zero.mp heq).resolve_right hy1.ne']
    let t := (x 1 - a 1) / (y 1 - a 1)
    have hx0_eq : x 0 - a 0 = t * (y 0 - a 0) := by dsimp [t]; field_simp [hy1.ne']; exact heq
    have hx1_eq : x 1 - a 1 = t * (y 1 - a 1) := by dsimp [t]; field_simp [hy1.ne']
    have ht_le : t ≤ 1 := by
      rw [hx0_eq, hx1_eq] at hle_sq; by_contra hgt; push Not at hgt
      nlinarith [mul_pos (by nlinarith : 0 < t ^ 2 - 1)
        (by positivity : 0 < (y 0 - a 0) ^ 2 + (y 1 - a 1) ^ 2)]
    have ht_lt : t < 1 := lt_of_le_of_ne ht_le fun ht1 ↦ hxy (by
      rw [ht1, one_mul] at hx0_eq hx1_eq; rw [PiLp.ext_iff, Fin.forall_fin_two]
      exact ⟨by linarith, by linarith⟩)
    refine ⟨1 - t, t, sub_nonneg.mpr ht_lt.le, (div_pos hx1 hy1).le, by ring, ?_⟩
    rw [PiLp.ext_iff, Fin.forall_fin_two]; constructor <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]; field_simp [hy1.ne']; linarith)
  · have hx1 : x 1 - a 1 = 0 := hx.elim (fun h ↦ by
      rw [hy1, mul_zero] at heq; linarith [(mul_eq_zero.mp heq.symm).resolve_left h.ne']) (·.1)
    have hx0 : 0 < x 0 - a 0 := hx.elim (fun _ ↦ by linarith) (·.2)
    let t := (x 0 - a 0) / (y 0 - a 0)
    have ht_lt : t < 1 := lt_of_le_of_ne ((div_le_one hy0).mpr (by nlinarith)) fun ht1 ↦ hxy (by
      have : x 0 - a 0 = y 0 - a 0 := by dsimp [t] at ht1; rwa [div_eq_one_iff_eq hy0.ne'] at ht1
      rw [PiLp.ext_iff, Fin.forall_fin_two]; exact ⟨by linarith, by linarith⟩)
    refine ⟨1 - t, t, sub_nonneg.mpr ht_lt.le, (div_pos hx0 hy0).le, by ring, ?_⟩
    rw [PiLp.ext_iff, Fin.forall_fin_two]; constructor <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]; field_simp [hy0.ne']; linarith)

private lemma upperHalf_angLe_trans {a x y z : EuclideanSpace ℝ (Fin 2)}
    (hux : 0 < x 1 - a 1 ∨ (x 1 - a 1 = 0 ∧ 0 < x 0 - a 0))
    (huy : 0 < y 1 - a 1 ∨ (y 1 - a 1 = 0 ∧ 0 < y 0 - a 0))
    (huz : 0 < z 1 - a 1 ∨ (z 1 - a 1 = 0 ∧ 0 < z 0 - a 0))
    (hxy : 0 < orient2D a x y ∨ (orient2D a x y = 0 ∧ ‖x - a‖ ≤ ‖y - a‖))
    (hyz : 0 < orient2D a y z ∨ (orient2D a y z = 0 ∧ ‖y - a‖ ≤ ‖z - a‖)) :
    0 < orient2D a x z ∨ (orient2D a x z = 0 ∧ ‖x - a‖ ≤ ‖z - a‖) := by
  have hid : (y 1 - a 1) * orient2D a x z =
      orient2D a x y * (z 1 - a 1) + orient2D a y z * (x 1 - a 1) := by simp [orient2D_def]; ring
  have hxy0 : 0 ≤ orient2D a x y := hxy.elim le_of_lt (·.1.ge)
  have hyz0 : 0 ≤ orient2D a y z := hyz.elim le_of_lt (·.1.ge)
  rcases huy with hy1 | ⟨hy1, hy0⟩
  · have h1 := mul_nonneg hxy0 (huz.elim le_of_lt (·.1.ge))
    have h2 := mul_nonneg hyz0 (hux.elim le_of_lt (·.1.ge))
    rcases eq_or_lt_of_le (by nlinarith : 0 ≤ orient2D a x z) with hxz0 | hxz_pos
    · right; refine ⟨hxz0.symm, ?_⟩; rw [← hxz0, mul_zero] at hid
      have hz1 : 0 < z 1 - a 1 := huz.elim id fun h ↦ by
        rw [orient2D_def, h.1] at hyz0; nlinarith [mul_pos h.2 hy1]
      have ho1 : orient2D a x y = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hz1.ne'
      have hx1 : 0 < x 1 - a 1 := hux.elim id fun h ↦ by
        rw [orient2D_def, h.1] at ho1; nlinarith [mul_pos h.2 hy1]
      have ho2 : orient2D a y z = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hx1.ne'
      exact (hxy.elim (fun h ↦ absurd ho1 h.ne') (·.2)).trans
        (hyz.elim (fun h ↦ absurd ho2 h.ne') (·.2))
    · exact Or.inl hxz_pos
  · have hx1 : x 1 - a 1 = 0 ∧ 0 < x 0 - a 0 := hux.elim
      (fun h ↦ by rw [orient2D_def, hy1, mul_zero, zero_sub] at hxy0; linarith [mul_pos h hy0]) id
    rcases huz with hz1 | ⟨hz1, _⟩
    · left; rw [orient2D_def, hx1.1]; nlinarith [mul_pos hx1.2 hz1]
    · right; refine ⟨by simp only [orient2D_def, hx1.1, hz1, mul_zero]; ring, ?_⟩
      exact (hxy.elim (fun h ↦ absurd (by simp [orient2D_def, hx1.1, hy1]) h.ne') (·.2)).trans
        (hyz.elim (fun h ↦ absurd (by simp [orient2D_def, hy1, hz1]) h.ne') (·.2))

private lemma classify_case_01_zero {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) (hnf : NoFourCollinear p) {a b0 b1 b2 b3 : Fin 5}
    (ha0 : a ≠ b0) (ha1 : a ≠ b1) (ha2 : a ≠ b2) (ha3 : a ≠ b3) (h01 : b0 ≠ b1)
    (h02 : b0 ≠ b2) (h03 : b0 ≠ b3) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (ho12_nn : 0 ≤ orient2D (p a) (p b1) (p b2)) (ho13_nn : 0 ≤ orient2D (p a) (p b1) (p b3))
    (ho23_nn : 0 ≤ orient2D (p a) (p b2) (p b3)) (ho03_pos : 0 < orient2D (p a) (p b0) (p b3))
    (hseg01 : p b0 ∈ segment ℝ (p a) (p b1))
    (hseg23_of : orient2D (p a) (p b2) (p b3) = 0 → p b2 ∈ segment ℝ (p a) (p b3)) :
    IsClassifiedPlanarFive p := by
  obtain ⟨_, t, _, ht_pos, hst, hpb0⟩ := segment_pos_weights hp_ne ha0 h01 hseg01
  have ho_seg : ∀ {z : Fin 5}, orient2D (p a) (p b0) (p z) = 0 ↔ orient2D (p a) (p b1) (p z) = 0 :=
    fun {z} ↦ by rw [orient2D_seg_left hst hpb0, mul_eq_zero]; simp [ht_pos.ne']
  have ho13_pos : 0 < orient2D (p a) (p b1) (p b3) :=
    lt_of_le_of_ne ho13_nn fun heq ↦ ho03_pos.ne' (ho_seg.mpr heq.symm)
  have ho12_pos : 0 < orient2D (p a) (p b1) (p b2) := lt_of_le_of_ne ho12_nn fun heq ↦
    not_three_orient_zero hnf ha0 ha1 ha2 h01 h02 h12
      (ho_seg.mpr (orient2D_self_right _ _)) (ho_seg.mpr heq.symm) heq.symm
  rcases le_or_gt 0 (orient2D (p b1) (p b3) (p b2)) with h132 | h132
  · exact ret_case3 ha1 ha3 ha0 ha2 h13 h01.symm h12 h03.symm h23.symm h02 ho13_pos
      (segment_subset_convexHull (by simp) (by simp) hseg01)
      ((mem_convexHull_triple_iff_orient2D_nonneg ho13_pos).mpr
        ⟨h132, by rw [orient2D_cyclic]; exact ho23_nn, ho12_pos.le⟩)
  · have ho23_pos : 0 < orient2D (p a) (p b2) (p b3) := lt_of_le_of_ne ho23_nn fun heq ↦ by
      obtain ⟨s, _, hs, _, hst', hpb2⟩ := segment_pos_weights hp_ne ha2 h23 (hseg23_of heq.symm)
      have : 0 ≤ orient2D (p b1) (p b3) (p b2) := by
        rw [← hpb2, orient2D_comb2 hst', orient2D_self_right, mul_zero, add_zero]
        exact mul_nonneg hs.le (by rw [← orient2D_cyclic]; exact ho13_pos.le)
      linarith
    exact ret_case2 ha1 ha2 ha3 ha0 h12 h13 h01.symm h23 h02.symm h03.symm ho12_pos
      (by rw [orient2D_swap_bc]; exact neg_pos.mpr h132) (by rw [← orient2D_cyclic]; exact ho23_pos)
      (by rw [orient2D_cyclic]; exact ho13_pos)
      (segment_subset_convexHull (by simp) (by simp) hseg01)
      (segment_subset_convexHull (by simp) (by simp) hseg01)

private lemma classify_case_23_zero {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) (hnf : NoFourCollinear p) {a b0 b1 b2 b3 : Fin 5}
    (ha0 : a ≠ b0) (ha1 : a ≠ b1) (ha2 : a ≠ b2) (ha3 : a ≠ b3) (h01 : b0 ≠ b1)
    (h02 : b0 ≠ b2) (h03 : b0 ≠ b3) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (ho01_pos : 0 < orient2D (p a) (p b0) (p b1)) (ho02_nn : 0 ≤ orient2D (p a) (p b0) (p b2))
    (ho12_nn : 0 ≤ orient2D (p a) (p b1) (p b2)) (ho13_nn : 0 ≤ orient2D (p a) (p b1) (p b3))
    (ho03_pos : 0 < orient2D (p a) (p b0) (p b3)) (hseg23 : p b2 ∈ segment ℝ (p a) (p b3))
    (hseg13_of : orient2D (p a) (p b1) (p b3) = 0 → p b1 ∈ segment ℝ (p a) (p b3)) :
    IsClassifiedPlanarFive p := by
  obtain ⟨_, t, _, ht_pos, hst, hpb2⟩ := segment_pos_weights hp_ne ha2 h23 hseg23
  have ho_seg : ∀ {z : Fin 5}, orient2D (p a) (p z) (p b2) = 0 ↔ orient2D (p a) (p z) (p b3) = 0 :=
    fun {z} ↦ by rw [← hpb2, orient2D_comb2 hst, orient2D_self_mid, mul_zero, zero_add,
      mul_eq_zero]; simp [ht_pos.ne']
  have ho02_pos : 0 < orient2D (p a) (p b0) (p b2) :=
    lt_of_le_of_ne ho02_nn fun heq ↦ ho03_pos.ne' (ho_seg.mp heq.symm)
  have ho12_pos : 0 < orient2D (p a) (p b1) (p b2) := lt_of_le_of_ne ho12_nn fun heq ↦
    not_three_orient_zero hnf ha1 ha2 ha3 h12 h13 h23 heq.symm (ho_seg.mp heq.symm)
      (ho_seg.mp (orient2D_self_right _ _))
  rcases le_or_gt 0 (orient2D (p b0) (p b3) (p b1)) with h031 | h031
  · exact ret_case3 ha0 ha3 ha1 ha2 h03 h01 h02 h13.symm h23.symm h12 ho03_pos
      ((mem_convexHull_triple_iff_orient2D_nonneg ho03_pos).mpr
        ⟨h031, by rw [orient2D_cyclic]; exact ho13_nn, ho01_pos.le⟩)
      (segment_subset_convexHull (by simp) (by simp) hseg23)
  · have h13_pos : 0 < orient2D (p b1) (p b3) (p a) := by
      rw [← orient2D_cyclic]; refine lt_of_le_of_ne ho13_nn fun heq ↦ ?_
      rcases hseg13_of heq.symm with ⟨s, _, hs, _, hst', hpb1⟩
      have : 0 ≤ orient2D (p b0) (p b3) (p b1) := by
        rw [← hpb1, orient2D_comb2 hst', orient2D_self_right, mul_zero, add_zero]
        exact mul_nonneg hs (by rw [← orient2D_cyclic]; exact ho03_pos.le)
      linarith
    exact ret_case2 ha3.symm h03.symm h13.symm h23.symm ha0 ha1 ha2 h01 h02 h12
      (by rw [orient2D_cyclic]; exact ho03_pos) ho01_pos
      (by rw [orient2D_swap_bc]; exact neg_pos.mpr h031) h13_pos
      (segment_subset_convexHull (by simp) (by simp) hseg23)
      (segment_subset_convexHull (by simp) (by simp) hseg23)

private lemma classify_case_12_zero {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) {a b0 b1 b2 b3 : Fin 5}
    (ha0 : a ≠ b0) (ha1 : a ≠ b1) (ha2 : a ≠ b2) (ha3 : a ≠ b3) (h01 : b0 ≠ b1)
    (h02 : b0 ≠ b2) (h03 : b0 ≠ b3) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (ho01_pos : 0 < orient2D (p a) (p b0) (p b1)) (ho23_pos : 0 < orient2D (p a) (p b2) (p b3))
    (ho03_pos : 0 < orient2D (p a) (p b0) (p b3)) (ho13_nn : 0 ≤ orient2D (p a) (p b1) (p b3))
    (hseg12 : p b1 ∈ segment ℝ (p a) (p b2)) : IsClassifiedPlanarFive p := by
  obtain ⟨s, t, hs_pos, _, hst, hpb1⟩ := segment_pos_weights hp_ne ha1 h12 hseg12
  have ho02_pos : 0 < orient2D (p a) (p b0) (p b2) := by
    have : orient2D (p a) (p b0) (p b1) = t * orient2D (p a) (p b0) (p b2) := by
      rw [← hpb1, orient2D_comb2 hst, orient2D_self_mid, mul_zero, zero_add]
    nlinarith
  rcases le_or_gt 0 (orient2D (p b0) (p b3) (p b2)) with h032 | h032
  · have hb2 : p b2 ∈ convexHull ℝ ({p a, p b0, p b3} : Set _) :=
      (mem_convexHull_triple_iff_orient2D_nonneg ho03_pos).mpr
        ⟨h032, by rw [orient2D_cyclic]; exact ho23_pos.le, ho02_pos.le⟩
    exact ret_case3 ha0 ha3 ha1 ha2 h03 h01 h02 h13.symm h23.symm h12 ho03_pos
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) hb2 hseg12) hb2
  · have h023 : 0 < orient2D (p b0) (p b2) (p b3) := by rw [orient2D_swap_bc]; linarith
    have h23a : 0 < orient2D (p b2) (p b3) (p a) := by rw [← orient2D_cyclic]; exact ho23_pos
    have h3a0 : 0 < orient2D (p b3) (p a) (p b0) := by rw [orient2D_cyclic]; exact ho03_pos
    rcases le_or_gt 0 (orient2D (p b0) (p b3) (p b1)) with h031 | h031
    · exact ret_case2 ha0 ha2 ha3 ha1 h02 h03 h01 h23 h12.symm h13.symm ho02_pos h023 h23a h3a0
        (segment_subset_convexHull (by simp) (by simp) hseg12)
        ((mem_convexHull_triple_iff_orient2D_nonneg h3a0).mpr
          ⟨ho01_pos.le, h031, by rw [orient2D_cyclic]; exact ho13_nn⟩)
    · have h231 : 0 < orient2D (p b2) (p b3) (p b1) := by
        rw [← hpb1, orient2D_comb2 hst, orient2D_self_mid, mul_zero, add_zero]
        exact mul_pos hs_pos h23a
      have h021 : 0 < orient2D (p b0) (p b2) (p b1) := by
        rw [← hpb1, orient2D_comb2 hst, orient2D_self_right, mul_zero, add_zero, ← orient2D_cyclic]
        exact mul_pos hs_pos ho02_pos
      exact ret_case2 h02 h03 ha0.symm h01 h23 ha2.symm h12.symm ha3.symm h13.symm ha1
        h023 h23a h3a0 ho02_pos ((mem_convexHull_triple_iff_orient2D_nonneg h023).mpr
          ⟨h231.le, by rw [orient2D_swap_ab]; linarith, h021.le⟩)
        (segment_subset_convexHull (by simp) (by simp) hseg12)

private lemma classify_strict_rays {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {a b0 b1 b2 b3 : Fin 5}
    (ha0 : a ≠ b0) (ha1 : a ≠ b1) (ha2 : a ≠ b2) (ha3 : a ≠ b3) (h01 : b0 ≠ b1)
    (h02 : b0 ≠ b2) (h03 : b0 ≠ b3) (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (ho01_pos : 0 < orient2D (p a) (p b0) (p b1)) (ho02_pos : 0 < orient2D (p a) (p b0) (p b2))
    (ho03_pos : 0 < orient2D (p a) (p b0) (p b3)) (ho12_pos : 0 < orient2D (p a) (p b1) (p b2))
    (ho13_pos : 0 < orient2D (p a) (p b1) (p b3)) (ho23_pos : 0 < orient2D (p a) (p b2) (p b3)) :
    IsClassifiedPlanarFive p := by
  have htri : ∀ {u v w x : Fin 5}, 0 < orient2D (p u) (p v) (p w) →
      0 ≤ orient2D (p v) (p w) (p x) → 0 ≤ orient2D (p w) (p u) (p x) →
      0 ≤ orient2D (p u) (p v) (p x) →
      p x ∈ convexHull ℝ ({p u, p v, p w} : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun ho h1 h2 h3 ↦ (mem_convexHull_triple_iff_orient2D_nonneg ho).mpr ⟨h1, h2, h3⟩
  rcases le_or_gt 0 (orient2D (p b0) (p b3) (p b1)) with h031 | h031 <;>
    rcases le_or_gt 0 (orient2D (p b0) (p b3) (p b2)) with h032 | h032
  · exact ret_case3 ha0 ha3 ha1 ha2 h03 h01 h02 h13.symm h23.symm h12 ho03_pos
      (htri ho03_pos h031 (by rw [orient2D_cyclic]; exact ho13_pos.le) ho01_pos.le)
      (htri ho03_pos h032 (by rw [orient2D_cyclic]; exact ho23_pos.le) ho02_pos.le)
  · have h021 : 0 < orient2D (p b0) (p b2) (p b1) := by
      have h : orient2D (p a) (p b0) (p b3) * orient2D (p b0) (p b2) (p b1) =
          orient2D (p a) (p b0) (p b1) * (-orient2D (p b0) (p b3) (p b2)) +
          orient2D (p a) (p b0) (p b2) * orient2D (p b0) (p b3) (p b1) := by
        simp only [orient2D_def]; ring
      nlinarith [mul_nonneg h031 ho02_pos.le, mul_pos ho01_pos (neg_pos.mpr h032)]
    exact ret_case2 ha0 ha2 ha3 ha1 h02 h03 h01 h23 h12.symm h13.symm ho02_pos
      (by rw [orient2D_swap_bc]; exact neg_pos.mpr h032) (by rw [← orient2D_cyclic]; exact ho23_pos)
      (by rw [orient2D_cyclic]; exact ho03_pos)
      (htri ho02_pos h021.le (by rw [orient2D_cyclic]; exact ho12_pos.le) ho01_pos.le)
      (htri (by rw [orient2D_cyclic]; exact ho03_pos) ho01_pos.le h031
        (by rw [orient2D_cyclic]; exact ho13_pos.le))
  · have h132 : 0 < orient2D (p b1) (p b3) (p b2) := by
      have h : orient2D (p a) (p b0) (p b3) * orient2D (p b1) (p b3) (p b2) =
          orient2D (p a) (p b2) (p b3) * (-orient2D (p b0) (p b3) (p b1)) +
          orient2D (p a) (p b1) (p b3) * orient2D (p b0) (p b3) (p b2) := by
        simp only [orient2D_def]; ring
      nlinarith [mul_nonneg h032 ho13_pos.le, mul_pos ho23_pos (neg_pos.mpr h031)]
    exact ret_case2 ha3.symm h03.symm h13.symm h23.symm ha0 ha1 ha2 h01 h02 h12
      (by rw [orient2D_cyclic]; exact ho03_pos) ho01_pos
      (by rw [orient2D_swap_bc]; exact neg_pos.mpr h031) (by rw [← orient2D_cyclic]; exact ho13_pos)
      (htri (by rw [orient2D_cyclic]; exact ho03_pos) ho02_pos.le h032
        (by rw [orient2D_cyclic]; exact ho23_pos.le))
      (htri (by rw [← orient2D_cyclic]; exact ho13_pos)
        (by rw [orient2D_cyclic]; exact ho23_pos.le) ho12_pos.le h132.le)
  · rcases le_or_gt 0 (orient2D (p b0) (p b2) (p b1)) with h021 | h021
    · have h023 : 0 < orient2D (p b0) (p b2) (p b3) := by rw [orient2D_swap_bc]; linarith
      have h231 : 0 < orient2D (p b2) (p b3) (p b1) := by
        have h : orient2D (p a) (p b0) (p b2) * orient2D (p b2) (p b3) (p b1) =
            orient2D (p a) (p b1) (p b2) * orient2D (p b0) (p b2) (p b3) +
            orient2D (p a) (p b2) (p b3) * orient2D (p b0) (p b2) (p b1) := by
          simp only [orient2D_def]; ring
        nlinarith [mul_nonneg h021 ho23_pos.le, mul_pos ho12_pos h023]
      exact ret_case2 h02 h03 ha0.symm h01 h23 ha2.symm h12.symm ha3.symm h13.symm ha1
        h023 (by rw [← orient2D_cyclic]; exact ho23_pos) (by rw [orient2D_cyclic]; exact ho03_pos)
        ho02_pos (htri h023 h231.le (by rw [orient2D_swap_ab]; linarith) h021)
        (htri ho02_pos h021 (by rw [orient2D_cyclic]; exact ho12_pos.le) ho01_pos.le)
    · rcases le_or_gt 0 (orient2D (p b1) (p b3) (p b2)) with h132 | h132
      · have h012 : 0 < orient2D (p b0) (p b1) (p b2) := by rw [orient2D_swap_bc]; linarith
        have h013 : 0 < orient2D (p b0) (p b1) (p b3) := by rw [orient2D_swap_bc]; linarith
        exact ret_case2 h13 ha1.symm h01.symm h12 ha3.symm h03.symm h23.symm ha0 ha2 h02
          (by rw [← orient2D_cyclic]; exact ho13_pos) (by rw [orient2D_cyclic]; exact ho03_pos)
          ho01_pos h013 (htri (by rw [← orient2D_cyclic]; exact ho13_pos)
            (by rw [orient2D_cyclic]; exact ho23_pos.le) ho12_pos.le h132)
          (htri h013 h132 (by rw [orient2D_swap_ab]; linarith [h032]) h012.le)
      · obtain ⟨σ, hσ⟩ := mk_perm5 a b0 b1 b2 b3 ha0 ha1 ha2 ha3 h01 h02 h03 h12 h13 h23
        refine ⟨σ, Or.inl fun i j k hij hjk ↦ ?_⟩; simp only [hσ]
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          first | contradiction | exact ho01_pos | exact ho02_pos | exact ho03_pos |
            exact ho12_pos | exact ho13_pos | exact ho23_pos |
            (rw [orient2D_swap_bc]; exact neg_pos.mpr ‹_›)

private lemma classify_planar_five {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hp_ne : Pairwise (fun i j ↦ p i ≠ p j)) (hnf : NoFourCollinear p) :
    IsClassifiedPlanarFive p := by
  obtain ⟨y_min, _, hy_min⟩ := Finset.exists_min_image Finset.univ (p · 1) Finset.univ_nonempty
  obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun i ↦ p i 1 = p y_min 1) (p · 0)
    ⟨y_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have ha_y : p a 1 = p y_min 1 := (Finset.mem_filter.mp ha_mem).2
  have hupper : ∀ j : Fin 5, j ≠ a →
      0 < p j 1 - p a 1 ∨ (p j 1 - p a 1 = 0 ∧ 0 < p j 0 - p a 0) := fun j hja ↦ by
    rcases eq_or_lt_of_le (ha_y ▸ hy_min j (Finset.mem_univ j)) with hjy | hjy
    · have hx_le := ha_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
      have hx_ne : p j 0 ≠ p a 0 := fun hx0 ↦ hja <| not_ne_iff.mp fun hne ↦
        hp_ne hne (by rw [PiLp.ext_iff, Fin.forall_fin_two]; exact ⟨hx0, by linarith⟩)
      exact Or.inr ⟨by linarith, lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hx_ne).symm⟩
    · exact Or.inl (by linarith)
  let angLeSub : { x : Fin 5 // x ≠ a } → { x : Fin 5 // x ≠ a } → Prop := fun x y ↦
    0 < orient2D (p a) (p x.1) (p y.1) ∨
      (orient2D (p a) (p x.1) (p y.1) = 0 ∧ ‖p x.1 - p a‖ ≤ ‖p y.1 - p a‖)
  have hang_tot : ∀ x y : { x : Fin 5 // x ≠ a }, angLeSub x y ∨ angLeSub y x := fun x y ↦ by
    rcases lt_trichotomy (orient2D (p a) (p x.1) (p y.1)) 0 with h | h | h
    · exact Or.inr (Or.inl (by rw [orient2D_swap_bc]; linarith))
    · exact (le_total ‖p x.1 - p a‖ ‖p y.1 - p a‖).elim (fun hle ↦ Or.inl (Or.inr ⟨h, hle⟩))
        fun hle ↦ Or.inr (Or.inr ⟨by rw [orient2D_swap_bc, h, neg_zero], hle⟩)
    · exact Or.inl (Or.inl h)
  let u : Fin 4 → { x : Fin 5 // x ≠ a } := fun k ↦ ⟨a.succAbove k, Fin.succAbove_ne a k⟩
  have hu_ne : ∀ i j : Fin 4, i ≠ j → u i ≠ u j := fun i j hij heq ↦
    hij (Fin.succAbove_right_injective (congrArg Subtype.val heq))
  obtain ⟨b0, b1, b2, b3, h01_s, h02_s, h03_s, h12_s, h13_s, h23_s,
      hb01, hb02, hb03, hb12, hb13, hb23⟩ := sort4_of_total_trans angLeSub hang_tot
      (fun x y z ↦ upperHalf_angLe_trans (hupper x.1 x.2) (hupper y.1 y.2) (hupper z.1 z.2))
      (u 0) (u 1) (u 2) (u 3) (hu_ne 0 1 (by decide)) (hu_ne 0 2 (by decide))
      (hu_ne 0 3 (by decide)) (hu_ne 1 2 (by decide)) (hu_ne 1 3 (by decide))
      (hu_ne 2 3 (by decide))
  have ha0 := b0.2.symm; have ha1 := b1.2.symm; have ha2 := b2.2.symm; have ha3 := b3.2.symm
  have h01 := h01_s ∘ Subtype.ext; have h02 := h02_s ∘ Subtype.ext; have h03 := h03_s ∘ Subtype.ext
  have h12 := h12_s ∘ Subtype.ext; have h13 := h13_s ∘ Subtype.ext; have h23 := h23_s ∘ Subtype.ext
  have ho_nn : ∀ {x y : { z : Fin 5 // z ≠ a }},
      angLeSub x y → 0 ≤ orient2D (p a) (p x.1) (p y.1) := fun h ↦ h.elim le_of_lt (·.1.ge)
  have hmem_seg_of : ∀ {x y : { z : Fin 5 // z ≠ a }}, angLeSub x y → x.1 ≠ y.1 →
      orient2D (p a) (p x.1) (p y.1) = 0 → p x.1 ∈ segment ℝ (p a) (p y.1) := fun {x y} hxy hne ho ↦
    seg_of_upperHalf_orient_zero (hupper _ x.2) (hupper _ y.2) (hp_ne hne) ho
      (hxy.elim (fun hlt ↦ absurd ho hlt.ne') (·.2))
  have ho03_pos : 0 < orient2D (p a) (p b0.1) (p b3.1) := by
    refine lt_of_le_of_ne (ho_nn hb03) fun h0 ↦ ?_
    obtain ⟨_, t, _, _, hst, hpb0⟩ :=
      segment_pos_weights hp_ne ha0 h03 (hmem_seg_of hb03 h03 h0.symm)
    have h31_0 : orient2D (p a) (p b3.1) (p b1.1) = 0 := by
      have hge1 : 0 ≤ orient2D (p a) (p b3.1) (p b1.1) := by
        have h01 := ho_nn hb01; rw [orient2D_seg_left hst hpb0] at h01; nlinarith
      have := ho_nn hb13; rw [orient2D_swap_bc] at this; linarith
    exact not_three_orient_zero hnf ha0 ha1 ha3 h01 h03 h13
      (by rw [orient2D_seg_left hst hpb0, h31_0, mul_zero]) h0.symm
      (by rw [orient2D_swap_bc, h31_0, neg_zero])
  by_cases h01_0 : orient2D (p a) (p b0.1) (p b1.1) = 0
  · exact classify_case_01_zero hp_ne hnf ha0 ha1 ha2 ha3 h01 h02 h03 h12 h13 h23 (ho_nn hb12)
      (ho_nn hb13) (ho_nn hb23) ho03_pos (hmem_seg_of hb01 h01 h01_0) (hmem_seg_of hb23 h23)
  have ho01_pos : 0 < orient2D (p a) (p b0.1) (p b1.1) := (ho_nn hb01).lt_of_ne' h01_0
  by_cases h23_0 : orient2D (p a) (p b2.1) (p b3.1) = 0
  · exact classify_case_23_zero hp_ne hnf ha0 ha1 ha2 ha3 h01 h02 h03 h12 h13 h23
      ho01_pos (ho_nn hb02) (ho_nn hb12) (ho_nn hb13) ho03_pos
      (hmem_seg_of hb23 h23 h23_0) (hmem_seg_of hb13 h13)
  have ho23_pos : 0 < orient2D (p a) (p b2.1) (p b3.1) := (ho_nn hb23).lt_of_ne' h23_0
  by_cases h12_0 : orient2D (p a) (p b1.1) (p b2.1) = 0
  · exact classify_case_12_zero hp_ne ha0 ha1 ha2 ha3 h01 h02 h03 h12 h13 h23
      ho01_pos ho23_pos ho03_pos (ho_nn hb13) (hmem_seg_of hb12 h12 h12_0)
  have ho12_pos : 0 < orient2D (p a) (p b1.1) (p b2.1) := (ho_nn hb12).lt_of_ne' h12_0
  have ho_gap : ∀ {x y z : { w : Fin 5 // w ≠ a }}, a ≠ x.1 → x.1 ≠ z.1 → angLeSub x z →
      0 ≤ orient2D (p a) (p x.1) (p z.1) → 0 < orient2D (p a) (p x.1) (p y.1) →
      0 < orient2D (p a) (p y.1) (p z.1) → 0 < orient2D (p a) (p x.1) (p z.1) :=
    fun {x y z} hax hxz haxz hnn hxy hyz ↦ lt_of_le_of_ne hnn fun heq ↦ by
      obtain ⟨_, ht, _, _, hst, hpx⟩ :=
        segment_pos_weights hp_ne hax hxz (hmem_seg_of haxz hxz heq.symm)
      have hxy' := orient2D_seg_left (z := p y.1) hst hpx
      rw [orient2D_swap_bc] at hyz; nlinarith
  exact classify_strict_rays ha0 ha1 ha2 ha3 h01 h02 h03 h12 h13 h23
    ho01_pos (ho_gap ha0 h02 hb02 (ho_nn hb02) ho01_pos ho12_pos) ho03_pos
    ho12_pos (ho_gap ha1 h13 hb13 (ho_nn hb13) ho12_pos ho23_pos) ho23_pos

end PlanarClassification

section MainTheorem

/-- Unconditional positive semidefiniteness of `shiftedWintnerConley m q lam * Matrix.diagonal m`
for every five-body planar (`configDim q ≤ 2`) central configuration with positive masses. -/
theorem posSemidef_shiftedWintnerConley_mul_diagonal_of_planar_five
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin 5 → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hdim : configDim q ≤ 2) :
    (shiftedWintnerConley m q lam * Matrix.diagonal m).PosSemidef := by
  by_cases hcol : configDim q ≤ 1
  · exact posSemidef_shiftedWintnerConley_mul_diagonal_of_collinear hm hq hcol
  · have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
    obtain ⟨p, _, hp, hdim_p, hZ⟩ := planar_embed_of_configDim_eq_two hM hq (by omega)
    rw [hZ]; by_contra hnot
    have hkla : IsKLAPlanarFive p (lam / totalMass m) :=
      isKLAPlanarFive_of_not_posSemidef hm hp hdim_p hnot
    have hnf : NoFourCollinear p := noFourCollinear_of_planar_five hm hp hdim_p
    obtain ⟨σ, hcase⟩ := classify_planar_five (fun _ _ h ↦ hp.isCollisionFree.ne h) hnf
    have hm' : ∀ k, 0 < (m ∘ σ) k := fun k ↦ hm (σ k)
    have hp' := (isCentralConfigWith_comp_equiv_iff σ).mpr hp
    have hkla' : IsKLAPlanarFive (p ∘ σ) (lam / totalMass (m ∘ σ)) := by
      rw [totalMass_comp_equiv]; exact isKLAPlanarFive_comp_equiv σ hkla
    rcases hcase with h1 | ⟨hq0, hq1, hq2, hq3, h4a, h4b⟩ | ⟨ho012, h3, h4⟩
    · exact elim_planar_five_case1 hm' hp' hkla' h1
    · exact elim_planar_five_case2 hm' hp' hkla' ⟨hq0, hq1, hq2, hq3⟩ h4a h4b
    · exact elim_planar_five_case3 hm' hp' (noFourCollinear_comp_equiv σ hnf) hkla' ho012 h3 h4

/-- Non-vacuity witness for `posSemidef_shiftedWintnerConley_mul_diagonal_of_planar_five`:
a centered regular square of unit-mass bodies plus a fifth unit-mass body at the origin in
`EuclideanSpace ℝ (Fin 2)` forms a planar central configuration whose product matrix
`shiftedWintnerConley m q lam * Matrix.diagonal m` is positive semidefinite. -/
theorem exists_planar_five_centralConfig_posSemidef :
    ∃ (m : Fin 5 → ℝ) (q : Fin 5 → EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      (∀ k, 0 < m k) ∧ IsCentralConfigWith m q lam ∧ configDim q ≤ 2 ∧
      (shiftedWintnerConley m q lam * Matrix.diagonal m).PosSemidef := by
  let e : Fin 5 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![0, 0]]
  let m : Fin 5 → ℝ := fun _ ↦ 1; let lam : ℝ := 5 / 4 + Real.sqrt 2 / 2
  have hm : ∀ k, 0 < m k := fun _ ↦ zero_lt_one
  have hM : totalMass m = 5 := by simp [totalMass_def, m]
  have hbar : barycenter m e = 0 := by
    rw [barycenter_def, hM, show (∑ j : Fin 5, m j • e j) = 0 by
      rw [Fin.sum_univ_five, PiLp.ext_iff, Fin.forall_fin_two]; constructor <;> simp [e, m],
      smul_zero]
  have hcol : IsCollisionFree e := isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have h0 := congrArg (· 0) heq; have h1 := congrArg (· 1) heq
    fin_cases i <;> fin_cases j <;> simp [e] at h0 h1 <;> first | exact absurd rfl hij | linarith
  have hdist : ∀ i j : Fin 5,
      ‖e i - e j‖ = Real.sqrt ((e i 0 - e j 0) ^ 2 + (e i 1 - e j 1) ^ 2) := fun i j ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  let rot90 : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearMap := { toFun := fun v ↦ WithLp.toLp 2 ![-v 1, v 0]
                       map_add' := fun u v ↦ by ext i; fin_cases i <;> [ (simp; ring); simp ]
                       map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
      norm_map' := fun v ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, add_comm] }
  let σ : Equiv.Perm (Fin 5) := ⟨![1, 2, 3, 0, 4], ![3, 0, 1, 2, 4],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hrot_e : rot90 ∘ e = e ∘ σ := by ext i k; fin_cases i <;> fin_cases k <;> simp [rot90, e, σ]
  have heq0 : newtonianGrad m e 0 + lam • (e 0 - barycenter m e) = 0 := by
    rw [newtonianGrad_apply, hbar, sub_zero,
      show Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hn01 : ‖e 0 - e 1‖ = Real.sqrt 2 := by rw [hdist]; simp [e]; norm_num
    have hn02 : ‖e 0 - e 2‖ = 2 := by rw [hdist]; simp [e]; norm_num
    have hn03 : ‖e 0 - e 3‖ = Real.sqrt 2 := by rw [hdist]; simp [e]; norm_num
    have hn04 : ‖e 0 - e 4‖ = 1 := by rw [hdist]; simp [e]
    have hinv : 1 / Real.sqrt 2 ^ 3 = Real.sqrt 2 / 4 := by
      rw [show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, Real.sq_sqrt (by norm_num)]]
      field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [hn01, hn02, hn03, hn04, PiLp.ext_iff, Fin.forall_fin_two]
    constructor <;> [ (simp [m, lam, e, hinv]; ring); simp [m, lam, e, hinv] ]
  have heq4 : newtonianGrad m e 4 + lam • (e 4 - barycenter m e) = 0 := by
    rw [newtonianGrad_apply, hbar, sub_zero,
      show Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hn4 : ∀ k : Fin 5, k ≠ 4 → ‖e 4 - e k‖ = 1 := fun k hk ↦ by
      fin_cases k <;> first | exact absurd rfl hk | (rw [hdist]; simp [e])
    rw [hn4 0 (by decide), hn4 1 (by decide), hn4 2 (by decide), hn4 3 (by decide),
      PiLp.ext_iff, Fin.forall_fin_two]; constructor <;> simp [m, e]
  have hrot_step : ∀ k : Fin 5, newtonianGrad m e k + lam • (e k - barycenter m e) = 0 →
      newtonianGrad m e (σ k) + lam • (e (σ k) - barycenter m e) = 0 := fun k hk ↦ by
    have h1 := congrArg rot90 hk; rw [map_add, map_smul, map_sub, map_zero] at h1
    have hL : rot90 (newtonianGrad m e k) = newtonianGrad m e (σ k) := by
      have h := congr_fun (newtonianGrad_comp_linearIsometry rot90 m e) k
      rw [Function.comp_apply, hrot_e] at h; change newtonianGrad (m ∘ σ) (e ∘ σ) k = _ at h
      rw [newtonianGrad_comp_equiv] at h; exact h.symm
    rw [hL, show rot90 (barycenter m e) = barycenter m e by rw [hbar, map_zero],
      show rot90 (e k) = e (σ k) from congr_fun hrot_e k] at h1; exact h1
  have heq1 := hrot_step 0 heq0; have heq2 := hrot_step 1 heq1; have heq3 := hrot_step 2 heq2
  have hcc : IsCentralConfigWith m e lam := isCentralConfigWith_iff.mpr ⟨hcol, fun k ↦ by
    fin_cases k <;> [exact heq0; exact heq1; exact heq2; exact heq3; exact heq4]⟩
  have hdim : configDim e ≤ 2 := (configDim_def e).symm ▸ (Submodule.finrank_le _).trans (by simp)
  exact ⟨m, e, lam, hm, hcc, hdim,
    posSemidef_shiftedWintnerConley_mul_diagonal_of_planar_five hm hcc hdim⟩

end MainTheorem

end Dynamics

end Papers.«arxiv_2308_12901»
