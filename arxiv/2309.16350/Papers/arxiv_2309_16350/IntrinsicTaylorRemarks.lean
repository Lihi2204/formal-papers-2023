module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350, https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.IntrinsicTaylor

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuity, Commutativity, Non-Commutativity (`rem-dx-dv`), and Smooth Non-Vacuity Witness

Formalizes Remark 2.8 (`rem-dx-dv`) of Manfredini–Pagliarani–Polidoro (`arXiv:2309.16350v1`):
continuity and commutativity of $\partial_v^\beta$ and $\partial_x^\gamma$ for
$(1+\vartheta)|\gamma| + |\beta| < \alpha$, failure of $[Z_i, Y] = 0$ on smooth functions
(`exists_ZiDeriv_YDeriv_ne`), and a non-trivial smooth witness in $C^\alpha$ for all $\vartheta,
\alpha > 0$, under standard Lean axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v1`):
  - Section 2.2, Remark `rem-dx-dv`: `partialV_partialX_continuous`,
    `partialV_partialX_eq_partialX_partialV`, `exists_ZiDeriv_YDeriv_ne`.
-/

public section
noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter Set KineticTransport.GalileanGroup
open scoped Topology

variable {d : ℕ}

private lemma partialX_single (j : Fin d) (f : PhaseSpace d → ℝ) :
    partialX (Pi.single j 1) f = XiDeriv j f := by
  have hne : (Pi.single j 1 : Fin d → ℕ) ≠ 0 := fun h ↦ by
    have := congrFun h j; simp at this
  obtain ⟨i, hi, hpeq, _⟩ := exists_last_nonzero_partialX hne f
  have hij : i = j := by by_contra h; simp [h] at hi
  subst hij
  have hup : Function.update (Pi.single i (1 : ℕ) : Fin d → ℕ) i
      ((Pi.single i (1 : ℕ) : Fin d → ℕ) i - 1) = 0 := by
    ext k; by_cases hk : k = i <;> simp [hk]
  rw [hpeq, hup, partialX_zero_idx]

private lemma XiDeriv_inIntrinsicHolder {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ)
    {f : PhaseSpace d → ℝ} (hf : InIntrinsicHolder θ δ f) (j : Fin d) :
    InIntrinsicHolder θ (δ - (1 + θ)) (XiDeriv j f) := by
  have h := (intrinsicHolder_characterization hθ (by linarith) hf 0 (Pi.single j 1) 0 (by
    have hmn : multiNorm (Pi.single j 1 : Fin d → ℕ) = 1 := by simp [multiNorm_apply]
    simpa [homDeg_apply, hmn, multiNorm_apply] using hδ)).2.1
  rw [show mixedDeriv 0 (Pi.single j 1) 0 f = XiDeriv j f from funext fun p ↦ by
      rw [mixedDeriv_apply, iterYDeriv_zero, partialV_zero_idx, partialX_single],
    show homDeg θ 0 (Pi.single j 1 : Fin d → ℕ) 0 = 1 + θ by
      simp [homDeg_apply, multiNorm_apply]] at h
  exact h

private lemma ZiDeriv_XiDeriv_comm {θ δ : ℝ} (hθ : 0 < θ) (hδ : 2 + θ < δ)
    {f : PhaseSpace d → ℝ} (hf : InIntrinsicHolder θ δ f) (i j : Fin d) (z : PhaseSpace d) :
    ZiDeriv i (XiDeriv j f) z = XiDeriv j (ZiDeriv i f) z := by
  have h1θ : 1 + θ < δ := by linarith
  have hX_reg : InIntrinsicHolder θ (δ - (1 + θ)) (XiDeriv j f) :=
    XiDeriv_inIntrinsicHolder hθ h1θ hf j
  have hZX_reg : InIntrinsicHolder θ (δ - (2 + θ)) (ZiDeriv i (XiDeriv j f)) := by
    have h := (step_Zi_of_one_lt hθ (by linarith : 1 < δ - (1 + θ)) hX_reg).2.1 i
    rwa [show δ - (1 + θ) - 1 = δ - (2 + θ) by ring] at h
  let φ : ℝ → ℝ → ℝ := fun s t ↦ f ⟨z.t, z.x + t • coordBasis j, z.v + s • coordBasis i⟩
  let φs : ℝ → ℝ → ℝ := fun s t ↦ ZiDeriv i f ⟨z.t, z.x + t • coordBasis j, z.v + s • coordBasis i⟩
  let φt : ℝ → ℝ → ℝ := fun s t ↦ XiDeriv j f ⟨z.t, z.x + t • coordBasis j, z.v + s • coordBasis i⟩
  let ψ : ℝ → ℝ → ℝ := fun s t ↦
    ZiDeriv i (XiDeriv j f) ⟨z.t, z.x + t • coordBasis j, z.v + s • coordBasis i⟩
  have hφt : ∀ s t : ℝ, HasDerivAt (fun r ↦ φ s r) (φt s t) t := fun s t ↦ by
    have h0 : HasDerivAt (fun u : ℝ ↦ f ⟨z.t, z.x + t • coordBasis j + u • coordBasis j,
        z.v + s • coordBasis i⟩) (φt s t) ((-t) + t) := by
      have hd0 := (XiDeriv_eq_commutator hθ h1θ hf j
        ⟨z.t, z.x + t • coordBasis j, z.v + s • coordBasis i⟩).1.hasDerivAt
      rw [neg_add_cancel]
      convert hd0 using 1
      · rfl
    have hd : HasDerivAt (fun r : ℝ ↦ (-t) + r) 1 t := by
      simpa using (hasDerivAt_id t).const_add (-t)
    exact ((h0.comp t hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp only [φ, Function.comp_def, add_assoc, ← add_smul, add_neg_cancel_left])).congr_deriv
      (mul_one _)
  have hφs : ∀ t : ℝ, HasDerivAt (fun r ↦ φ r t) (φs 0 t) 0 := fun t ↦ by
    simpa [φ, φs, expZ_def, zero_smul, add_zero] using
      (step_Zi_of_one_lt hθ (by linarith : 1 < δ) hf).1 i ⟨z.t, z.x + t • coordBasis j, z.v⟩
  have hψ : ∀ s t : ℝ, HasDerivAt (fun r ↦ φt r t) (ψ s t) s := fun s t ↦ by
    have h0 : HasDerivAt (fun u : ℝ ↦ XiDeriv j f (expZ (coordBasis i) u
        ⟨z.t, z.x + t • coordBasis j, z.v + s • coordBasis i⟩)) (ψ s t) ((-s) + s) := by
      rw [neg_add_cancel]
      exact (step_Zi_of_one_lt hθ (by linarith : 1 < δ - (1 + θ)) hX_reg).1 i
        ⟨z.t, z.x + t • coordBasis j, z.v + s • coordBasis i⟩
    have hd : HasDerivAt (fun r : ℝ ↦ (-s) + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add (-s)
    exact ((h0.comp s hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp only [φt, Function.comp_def, expZ_def, add_assoc, ← add_smul,
        add_neg_cancel_left])).congr_deriv (mul_one _)
  have hψ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ψ p.1 p.2) (0, 0) :=
    ((continuous_of_inIntrinsicHolder hθ (by linarith : 0 < δ - (2 + θ)) hZX_reg).comp
      (continuous_mk_of_continuous continuous_const
        (continuous_const.add (continuous_snd.smul continuous_const))
        (continuous_const.add (continuous_fst.smul continuous_const)))).continuousAt
  have hcl := (clairaut_2d_zero hφt hφs hψ hψ_cont).deriv.symm
  dsimp only [φs, ψ] at hcl
  simp only [zero_smul, add_zero] at hcl
  exact hcl

private lemma iterZiDeriv_XiDeriv_comm {θ : ℝ} (hθ : 0 < θ) :
    ∀ (r : ℕ) (δ : ℝ) {f : PhaseSpace d → ℝ}, (r : ℝ) + (1 + θ) < δ → InIntrinsicHolder θ δ f →
      ∀ (i j : Fin d) (z : PhaseSpace d),
        (ZiDeriv i)^[r] (XiDeriv j f) z = XiDeriv j ((ZiDeriv i)^[r] f) z := by
  intro r; induction r with
  | zero => intro _ f _ _ _ _ _; simp
  | succ r ih =>
    intro δ f hr hf i j z; push_cast at hr
    have h2θ : 2 + θ < δ := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      funext (ZiDeriv_XiDeriv_comm hθ h2θ hf i j)]
    exact ih (δ - 1) (by linarith) ((step_Zi_of_one_lt hθ (by linarith : 1 < δ) hf).2.1 i) i j z

private lemma partialV_foldr_reg {θ : ℝ} (hθ : 0 < θ) (β : Fin d → ℕ) :
    ∀ (l : List (Fin d)), l.Nodup → ∀ (γ : ℝ) (g : PhaseSpace d → ℝ),
      ∑ m ∈ l.toFinset, (β m : ℝ) < γ → InIntrinsicHolder θ γ g →
      InIntrinsicHolder θ (γ - ∑ m ∈ l.toFinset, (β m : ℝ))
        (l.foldr (fun m h ↦ (ZiDeriv m)^[β m] h) g) := by
  intro l; induction l with
  | nil => intro _ γ g _ hg; simpa using hg
  | cons c l ih =>
    intro hnd γ g hγ hg; rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)] at hγ ⊢
    have hrec := ih hnd.2 γ g (by linarith [(Nat.cast_nonneg (β c) : (0 : ℝ) ≤ (β c : ℝ))]) hg
    have h0_sub : 0 < γ - (β c : ℝ) - ∑ m ∈ l.toFinset, (β m : ℝ) := by linarith
    have hrec' : InIntrinsicHolder θ ((β c : ℝ) + (γ - (β c : ℝ) -
        ∑ m ∈ l.toFinset, (β m : ℝ))) (l.foldr (fun m h ↦ (ZiDeriv m)^[β m] h) g) := by
      convert hrec using 2; ring
    rw [List.foldr_cons, show γ - ((β c : ℝ) + ∑ m ∈ l.toFinset, (β m : ℝ)) =
      γ - (β c : ℝ) - ∑ m ∈ l.toFinset, (β m : ℝ) by ring]
    simpa using iterZiDeriv_inIntrinsicHolder hθ h0_sub hrec' c le_rfl

private lemma partialV_XiDeriv_comm {θ δ : ℝ} (hθ : 0 < θ) (β : Fin d → ℕ)
    (l : List (Fin d)) (hnd : l.Nodup) :
    ∀ {f : PhaseSpace d → ℝ}, (∑ m ∈ l.toFinset, (β m : ℝ)) + (1 + θ) < δ →
      InIntrinsicHolder θ δ f → ∀ (j : Fin d) (z : PhaseSpace d),
        l.foldr (fun m g ↦ (ZiDeriv m)^[β m] g) (XiDeriv j f) z =
          XiDeriv j (l.foldr (fun m g ↦ (ZiDeriv m)^[β m] g) f) z := by
  induction l with
  | nil => intro f _ _ _ _; rfl
  | cons a l ih =>
    intro f hlt hf j z; rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)] at hlt
    have hlt_l : ∑ m ∈ l.toFinset, (β m : ℝ) + (1 + θ) < δ := by
      linarith [(Nat.cast_nonneg (β a) : (0 : ℝ) ≤ (β a : ℝ))]
    simp only [List.foldr_cons]; rw [funext (ih hnd.2 hlt_l hf j)]
    exact iterZiDeriv_XiDeriv_comm hθ (β a) _ (by linarith)
      (partialV_foldr_reg hθ β l hnd.2 δ f (by linarith) hf) a j z

private lemma partialV_iterXiDeriv_comm {θ : ℝ} (hθ : 0 < θ) (β : Fin d → ℕ) (j : Fin d) :
    ∀ (s : ℕ) (δ : ℝ) {f : PhaseSpace d → ℝ}, (multiNorm β : ℝ) + (1 + θ) * (s : ℝ) < δ →
      InIntrinsicHolder θ δ f → ∀ z : PhaseSpace d,
        partialV β ((XiDeriv j)^[s] f) z = (XiDeriv j)^[s] (partialV β f) z := by
  intro s; induction s with
  | zero => intro _ f _ _ _; simp
  | succ s ih =>
    intro δ f hlt hf z; push_cast at hlt
    have h0 : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ (1 + θ) * (s : ℝ) := by positivity
    have hX_reg := XiDeriv_inIntrinsicHolder hθ (by linarith : 1 + θ < δ) hf j
    have hcomm_one : ∀ {g : PhaseSpace d → ℝ}, (multiNorm β : ℝ) + (1 + θ) < δ →
        InIntrinsicHolder θ δ g → ∀ w, partialV β (XiDeriv j g) w = XiDeriv j (partialV β g) w :=
      fun {g} hgt hg w ↦ by
        rw [partialV_apply, show partialV β g =
          (List.finRange d).foldr (fun m h ↦ (ZiDeriv m)^[β m] h) g from
            funext fun q ↦ partialV_apply β g q]
        exact partialV_XiDeriv_comm hθ β (List.finRange d) (List.nodup_finRange d)
          (by simpa [multiNorm_apply, List.toFinset_finRange] using hgt) hg j w
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      funext fun w ↦ ih (δ - (1 + θ)) (by linarith) hX_reg w,
      funext fun w ↦ hcomm_one (by linarith) hf w]

/-- Remark 2.8 (`rem-dx-dv`): both $\partial_v^\beta \partial_x^\gamma u$ and
$\partial_x^\gamma \partial_v^\beta u$ are globally continuous whenever
$(1 + \vartheta)|\gamma| + |\beta| < \alpha$. -/
theorem partialV_partialX_continuous {θ α : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ α u) (γ β : Fin d → ℕ)
    (hdeg : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α) :
    Continuous (partialV β (partialX γ u)) ∧ Continuous (partialX γ (partialV β u)) := by
  have hα : 0 < α := lt_of_le_of_lt (by positivity) hdeg
  have h1 := (intrinsicHolder_characterization hθ hα hu 0 γ β
    (by simpa [homDeg_apply] using hdeg)).2.1
  rw [show mixedDeriv 0 γ β u = partialV β (partialX γ u) from funext fun z ↦ by
      simp [mixedDeriv_apply],
    show homDeg θ 0 γ β = (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) by
      simp [homDeg_apply]] at h1
  have hβ_lt : (multiNorm β : ℝ) < α := by
    have : 0 ≤ (1 + θ) * (multiNorm γ : ℝ) := by positivity
    linarith
  have hV_reg := (partialVExists_of_inIntrinsicHolder hθ hu hβ_lt).2.1
  have h2 := (intrinsicHolder_characterization hθ (sub_pos.mpr hβ_lt) hV_reg 0 γ 0
    (by simpa [homDeg_apply, multiNorm_apply] using show (1 + θ) * (multiNorm γ : ℝ) <
      α - (multiNorm β : ℝ) by linarith)).2.1
  rw [show mixedDeriv 0 γ 0 (partialV β u) = partialX γ (partialV β u) from funext fun z ↦ by
      simp [mixedDeriv_apply, partialV_zero_idx],
    show homDeg θ 0 γ 0 = (1 + θ) * (multiNorm γ : ℝ) by
      simp [homDeg_apply, multiNorm_apply]] at h2
  exact ⟨continuous_of_inIntrinsicHolder hθ (sub_pos.mpr hdeg) h1,
    continuous_of_inIntrinsicHolder hθ (by linarith) h2⟩

private lemma partialX_foldr_reg {θ : ℝ} (hθ : 0 < θ) (γ : Fin d → ℕ) :
    ∀ (l : List (Fin d)), l.Nodup → ∀ (c : ℝ) (f : PhaseSpace d → ℝ),
      (1 + θ) * (∑ m ∈ l.toFinset, (γ m : ℝ)) < c → InIntrinsicHolder θ c f →
      InIntrinsicHolder θ (c - (1 + θ) * ∑ m ∈ l.toFinset, (γ m : ℝ))
        (l.foldr (fun m g ↦ (XiDeriv m)^[γ m] g) f) := by
  have hX_iter : ∀ (a : Fin d) (s : ℕ) (c : ℝ) (g : PhaseSpace d → ℝ),
      (1 + θ) * (s : ℝ) < c → InIntrinsicHolder θ c g →
      InIntrinsicHolder θ (c - (1 + θ) * (s : ℝ)) ((XiDeriv a)^[s] g) := by
    intro a s; induction s with
    | zero => intro c g _ hg; simpa using hg
    | succ s ihs =>
      intro c g hc hg; push_cast at hc
      have hs0 : 0 ≤ (1 + θ) * (s : ℝ) := by positivity
      have hstep := XiDeriv_inIntrinsicHolder hθ (by linarith : 1 + θ < c) hg a
      have hrec := ihs (c - (1 + θ)) (XiDeriv a g) (by linarith) hstep
      rw [← Function.iterate_succ_apply] at hrec
      simpa [Nat.cast_succ, show c - (1 + θ) - (1 + θ) * (s : ℝ) =
        c - (1 + θ) * ((s : ℝ) + 1) by ring] using hrec
  intro l; induction l with
  | nil => intro _ c f _ hf; simpa using hf
  | cons a l ih =>
    intro hnd c f hc hf; rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), mul_add] at hc ⊢
    have hrec := ih hnd.2 c f (by linarith [show 0 ≤ (1 + θ) * (γ a : ℝ) by positivity]) hf
    simpa [List.foldr_cons, sub_sub, add_comm] using hX_iter a (γ a)
      (c - (1 + θ) * ∑ m ∈ l.toFinset, (γ m : ℝ)) _ (by linarith) hrec

/-- Remark 2.8 (`rem-dx-dv`): spatial and velocity multi-index partial derivatives commute,
$\partial_v^\beta \partial_x^\gamma u = \partial_x^\gamma \partial_v^\beta u$, whenever
$(1 + \vartheta)|\gamma| + |\beta| < \alpha$. -/
theorem partialV_partialX_eq_partialX_partialV {θ α : ℝ} (hθ : 0 < θ)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) (γ β : Fin d → ℕ)
    (hdeg : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α) (z : PhaseSpace d) :
    partialV β (partialX γ u) z = partialX γ (partialV β u) z := by
  rw [show partialX γ u = (List.finRange d).foldr (fun m g ↦ (XiDeriv m)^[γ m] g) u from
      funext fun w ↦ partialX_apply γ u w, partialX_apply]
  suffices hlist : ∀ (l : List (Fin d)), l.Nodup → ∀ (a : ℝ) (f : PhaseSpace d → ℝ),
      (1 + θ) * (∑ m ∈ l.toFinset, (γ m : ℝ)) + (multiNorm β : ℝ) < a →
      InIntrinsicHolder θ a f → ∀ w,
        partialV β (l.foldr (fun m g ↦ (XiDeriv m)^[γ m] g) f) w =
          l.foldr (fun m g ↦ (XiDeriv m)^[γ m] g) (partialV β f) w from
    hlist (List.finRange d) (List.nodup_finRange d) α u
      (by simpa [multiNorm_apply, List.toFinset_finRange] using hdeg) hu z
  intro l; induction l with
  | nil => intro _ _ _ _ _ _; rfl
  | cons a l ih =>
    intro hnd b f hlt hf w; rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1), mul_add] at hlt
    have hlt_l : (1 + θ) * ∑ m ∈ l.toFinset, (γ m : ℝ) + (multiNorm β : ℝ) < b := by
      linarith [show 0 ≤ (1 + θ) * (γ a : ℝ) by positivity]
    have hl_reg := partialX_foldr_reg hθ γ l hnd.2 b f
      (by linarith [(Nat.cast_nonneg (multiNorm β) : (0 : ℝ) ≤ (multiNorm β : ℝ))]) hf
    have hcomm := partialV_iterXiDeriv_comm hθ β a (γ a) _ (by linarith) hl_reg w
    have hih : partialV β (l.foldr (fun m g ↦ (XiDeriv m)^[γ m] g) f) =
        l.foldr (fun m g ↦ (XiDeriv m)^[γ m] g) (partialV β f) :=
      funext fun q ↦ ih hnd.2 b f hlt_l hf q
    simp only [List.foldr_cons, hcomm, hih]

private lemma pow_mul_exp_neg_sq_le (m : ℕ) (v : ℝ) :
    |v ^ m * Real.exp (-(v ^ 2))| ≤ (1 + (m.factorial : ℝ)) := by
  have h1 : (v ^ 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (v ^ 2) :=
    Real.pow_div_factorial_le_exp (v ^ 2) (sq_nonneg v) m
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h2m : |v| ^ (2 * m) * Real.exp (-(v ^ 2)) ≤ (m.factorial : ℝ) := by
    rw [pow_mul, sq_abs, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc (v ^ 2) ^ m = (m.factorial : ℝ) * ((v ^ 2) ^ m / (m.factorial : ℝ)) := by
          field_simp [hfac_pos.ne']
      _ ≤ (m.factorial : ℝ) * Real.exp (v ^ 2) := mul_le_mul_of_nonneg_left h1 hfac_pos.le
  have hm_le : |v| ^ m ≤ 1 + |v| ^ (2 * m) := by
    by_cases hv : |v| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg v) hv).trans (by linarith [pow_nonneg (abs_nonneg v) (2 * m)])
    · exact (pow_le_pow_right₀ (not_le.mp hv).le (by omega : m ≤ 2 * m)).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hexp1 : Real.exp (-(v ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg v])
  nlinarith [Real.exp_pos (-(v ^ 2))]

private def trigGaussEval {N : ℕ} (a b : Fin N → ℝ) (z : PhaseSpace 1) : ℝ :=
  ∑ m : Fin N, (a m * Real.cos (z.x.ofLp 0) + b m * Real.sin (z.x.ofLp 0)) *
    (z.v.ofLp 0) ^ (m : ℕ) * Real.exp (-(z.v.ofLp 0) ^ 2)

private def IsTrigGauss (u : PhaseSpace 1 → ℝ) : Prop :=
  ∃ (N : ℕ) (a b : Fin N → ℝ), u = trigGaussEval a b

private lemma isTrigGauss_bounded {u : PhaseSpace 1 → ℝ} (hu : IsTrigGauss u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : PhaseSpace 1, |u z| ≤ B := by
  obtain ⟨N, a, b, rfl⟩ := hu
  refine ⟨∑ m : Fin N, (|a m| + |b m|) * (1 + ((m : ℕ).factorial : ℝ)),
    Finset.sum_nonneg fun m _ ↦ by positivity, fun z ↦ ?_⟩
  dsimp only [trigGaussEval]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [mul_assoc, abs_mul]
  have htrig : |a m * Real.cos (z.x.ofLp 0) + b m * Real.sin (z.x.ofLp 0)| ≤ |a m| + |b m| :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
      ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))))
  exact mul_le_mul htrig (pow_mul_exp_neg_sq_le (m : ℕ) (z.v.ofLp 0)) (abs_nonneg _) (by positivity)

private lemma abs_sub_le_of_bound {φ ψ : ℝ → ℝ} {B : ℝ}
    (hd : ∀ r, HasDerivAt φ (ψ r) r) (hb : ∀ r, |ψ r| ≤ B) (τ : ℝ) :
    |φ τ - φ 0| ≤ B * |τ| := by
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · obtain ⟨r, _, heq⟩ := exists_hasDerivAt_eq_slope φ ψ hlt
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
    rw [show φ τ - φ 0 = ψ r * τ by
      have := (div_eq_iff (sub_ne_zero.mpr hlt.ne.symm)).mp heq.symm; linarith, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb r) (abs_nonneg τ)
  · simp
  · obtain ⟨r, _, heq⟩ := exists_hasDerivAt_eq_slope φ ψ hgt
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
    rw [show φ τ - φ 0 = ψ r * τ by
      have := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp heq.symm; linarith, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb r) (abs_nonneg τ)

private lemma isTrigGauss_Y_props {u : PhaseSpace 1 → ℝ} (hu : IsTrigGauss u) :
    (∀ z, YDifferentiableAt u z) ∧ IsTrigGauss (YDeriv u) ∧
      ∃ BY : ℝ, 0 ≤ BY ∧ ∀ z τ, |u (expY τ z) - u z| ≤ BY * |τ| := by
  obtain ⟨N, a, b, rfl⟩ := hu
  let g : PhaseSpace 1 → ℝ := fun z ↦
    ∑ m : Fin N, (b m * Real.cos (z.x.ofLp 0) + (-a m) * Real.sin (z.x.ofLp 0)) *
      (z.v.ofLp 0) ^ ((m : ℕ) + 1) * Real.exp (-(z.v.ofLp 0) ^ 2)
  have hder : ∀ (z : PhaseSpace 1) (τ : ℝ),
      HasDerivAt (fun r ↦ trigGaussEval a b (expY r z)) (g (expY τ z)) τ := fun z τ ↦ by
    have hfun : (fun r ↦ trigGaussEval a b (expY r z)) = fun r ↦
        ∑ m : Fin N, (a m * Real.cos (z.x.ofLp 0 + r * z.v.ofLp 0) +
          b m * Real.sin (z.x.ofLp 0 + r * z.v.ofLp 0)) *
          ((z.v.ofLp 0) ^ (m : ℕ) * Real.exp (-(z.v.ofLp 0) ^ 2)) := by
      ext r; simp only [trigGaussEval, expY_x, expY_v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mul_assoc]
    rw [hfun]; refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ z.x.ofLp 0 + r * z.v.ofLp 0) (z.v.ofLp 0) τ := by
      simpa using ((hasDerivAt_id τ).mul_const (z.v.ofLp 0)).const_add (z.x.ofLp 0)
    have hres := (((Real.hasDerivAt_cos _).comp τ hlin).const_mul (a m)).add
      (((Real.hasDerivAt_sin _).comp τ hlin).const_mul (b m)) |>.mul_const
        ((z.v.ofLp 0) ^ (m : ℕ) * Real.exp (-(z.v.ofLp 0) ^ 2))
    refine (hres.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv
      ?_
    simp only [expY_x, expY_v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pow_succ]; ring
  have hYdiff : ∀ z, YDifferentiableAt (trigGaussEval a b) z := fun z ↦ (hder z 0).differentiableAt
  have hYeq : YDeriv (trigGaussEval a b) = g := funext fun z ↦ by
    have hd := (hder z 0).deriv
    rw [expY_zero] at hd
    exact hd
  have hg_tg : IsTrigGauss g := by
    let a' : Fin (N + 1) → ℝ := fun k ↦ if hk : 0 < (k : ℕ) then b ⟨k - 1, by omega⟩ else 0
    let b' : Fin (N + 1) → ℝ := fun k ↦ if hk : 0 < (k : ℕ) then -a ⟨k - 1, by omega⟩ else 0
    refine ⟨N + 1, a', b', funext fun z ↦ ?_⟩
    dsimp only [g, trigGaussEval]; rw [Fin.sum_univ_succ]
    simp only [a', b', Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero,
      zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]
  obtain ⟨BY, hBY, hBY_bd⟩ := isTrigGauss_bounded hg_tg
  exact ⟨hYdiff, hYeq ▸ hg_tg, BY, hBY, fun z τ ↦ by
    simpa [expY_zero] using abs_sub_le_of_bound (hder z) (fun r ↦ hBY_bd (expY r z)) τ⟩

private lemma isTrigGauss_Z_props {u : PhaseSpace 1 → ℝ} (hu : IsTrigGauss u) :
    (∀ z, ZiDifferentiableAt 0 u z) ∧ IsTrigGauss (ZiDeriv 0 u) ∧
      ∃ BZ : ℝ, 0 ≤ BZ ∧ ∀ z τ, |u (expZ (coordBasis 0) τ z) - u z| ≤ BZ * |τ| := by
  obtain ⟨N, a, b, rfl⟩ := hu
  let g : PhaseSpace 1 → ℝ := fun z ↦
    ∑ m : Fin N, (a m * Real.cos (z.x.ofLp 0) + b m * Real.sin (z.x.ofLp 0)) *
      (((m : ℕ) : ℝ) * (z.v.ofLp 0) ^ ((m : ℕ) - 1) - 2 * (z.v.ofLp 0) ^ ((m : ℕ) + 1)) *
      Real.exp (-(z.v.ofLp 0) ^ 2)
  have hder : ∀ (z : PhaseSpace 1) (τ : ℝ),
      HasDerivAt (fun r ↦ trigGaussEval a b (expZ (coordBasis 0) r z))
        (g (expZ (coordBasis 0) τ z)) τ := fun z τ ↦ by
    have hfun : (fun r ↦ trigGaussEval a b (expZ (coordBasis 0) r z)) = fun r ↦
        ∑ m : Fin N, (a m * Real.cos (z.x.ofLp 0) + b m * Real.sin (z.x.ofLp 0)) *
          ((z.v.ofLp 0 + r) ^ (m : ℕ) * Real.exp (-(z.v.ofLp 0 + r) ^ 2)) := by
      ext r; simp [trigGaussEval, expZ_x, expZ_v, coordBasis_apply, mul_assoc]
    rw [hfun]; refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have hv : HasDerivAt (fun r : ℝ ↦ z.v.ofLp 0 + r) 1 τ := by
      simpa using (hasDerivAt_id τ).const_add (z.v.ofLp 0)
    refine (((hv.pow (m : ℕ)).mul ((hv.pow 2).neg).exp).const_mul
      (a m * Real.cos (z.x.ofLp 0) + b m * Real.sin (z.x.ofLp 0))).congr_deriv ?_
    simp only [expZ_x, expZ_v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordBasis_apply,
      ↓reduceIte, mul_one]
    cases (m : ℕ) with | zero => simp; ring | succ k => simp [pow_succ]; ring
  have hg_tg : IsTrigGauss g := by
    let a₁ : Fin (N + 1) → ℝ := fun k ↦ if hk : (k : ℕ) + 1 < N then
      (((k : ℕ) + 1 : ℕ) : ℝ) * a ⟨(k : ℕ) + 1, hk⟩ else 0
    let b₁ : Fin (N + 1) → ℝ := fun k ↦ if hk : (k : ℕ) + 1 < N then
      (((k : ℕ) + 1 : ℕ) : ℝ) * b ⟨(k : ℕ) + 1, hk⟩ else 0
    let a₂ : Fin (N + 1) → ℝ := fun k ↦
      if hk : 0 < (k : ℕ) then -2 * a ⟨(k : ℕ) - 1, by omega⟩ else 0
    let b₂ : Fin (N + 1) → ℝ := fun k ↦
      if hk : 0 < (k : ℕ) then -2 * b ⟨(k : ℕ) - 1, by omega⟩ else 0
    refine ⟨N + 1, fun k ↦ a₁ k + a₂ k, fun k ↦ b₁ k + b₂ k, funext fun z ↦ ?_⟩
    have hsplit : trigGaussEval (fun k ↦ a₁ k + a₂ k) (fun k ↦ b₁ k + b₂ k) z =
        trigGaussEval a₁ b₁ z + trigGaussEval a₂ b₂ z := by
      dsimp only [trigGaussEval]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs₁ : trigGaussEval a₁ b₁ z =
        ∑ m : Fin N, (a m * Real.cos (z.x.ofLp 0) + b m * Real.sin (z.x.ofLp 0)) *
          (((m : ℕ) : ℝ) * (z.v.ofLp 0) ^ ((m : ℕ) - 1)) * Real.exp (-(z.v.ofLp 0) ^ 2) := by
      dsimp only [trigGaussEval]
      cases N with
      | zero => simp [a₁, b₁]
      | succ M =>
        conv_lhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        conv_rhs => rw [Fin.sum_univ_succ]
        have hlast₁ : a₁ (Fin.last (M + 1)) = 0 ∧ b₁ (Fin.last (M + 1)) = 0 := by
          simp [a₁, b₁, Fin.val_last]
        have hlast₂ : a₁ (Fin.last M).castSucc = 0 ∧ b₁ (Fin.last M).castSucc = 0 := by
          simp [a₁, b₁, Fin.val_castSucc, Fin.val_last]
        simp only [hlast₁.1, hlast₁.2, hlast₂.1, hlast₂.2, Fin.val_zero, Nat.cast_zero, mul_zero,
          zero_mul, add_zero, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hlt : (k.castSucc.castSucc : ℕ) + 1 < M + 1 := by simp [Fin.val_castSucc, k.isLt]
        have ha₁ : a₁ k.castSucc.castSucc = ((k.succ : ℕ) : ℝ) * a k.succ := by
          dsimp only [a₁]; split_ifs; congr 1
        have hb₁ : b₁ k.castSucc.castSucc = ((k.succ : ℕ) : ℝ) * b k.succ := by
          dsimp only [b₁]; split_ifs; congr 1
        rw [ha₁, hb₁]
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]; ring
    have hs₂ : trigGaussEval a₂ b₂ z =
        ∑ m : Fin N, (a m * Real.cos (z.x.ofLp 0) + b m * Real.sin (z.x.ofLp 0)) *
          (-(2 * (z.v.ofLp 0) ^ ((m : ℕ) + 1))) * Real.exp (-(z.v.ofLp 0) ^ 2) := by
      dsimp only [trigGaussEval]; rw [Fin.sum_univ_succ]
      simp only [a₂, b₂, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero,
        zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hs₁, hs₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [g]; ring
  obtain ⟨BZ, hBZ, hBZ_bd⟩ := isTrigGauss_bounded hg_tg
  have hZeq : ZiDeriv 0 (trigGaussEval a b) = g := funext fun z ↦ by
    have hd := (hder z 0).deriv
    rw [expZ_zero] at hd
    exact hd
  refine ⟨fun z ↦ (hder z 0).differentiableAt, hZeq ▸ hg_tg, BZ, hBZ, fun z τ ↦ ?_⟩
  simpa [expZ_zero] using abs_sub_le_of_bound (hder z) (fun r ↦ hBZ_bd (expZ (coordBasis 0) r z)) τ

private lemma holder_bound_of_lip {p B L τ x : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (h1 : x ≤ L * |τ|) (h2 : x ≤ 2 * B) :
    x ≤ max (2 * B) L * |τ| ^ p := by
  by_cases hτ : |τ| ≤ 1
  · by_cases hτ0 : τ = 0
    · subst hτ0; simp only [abs_zero, mul_zero] at h1
      exact h1.trans (by positivity)
    · exact h1.trans (mul_le_mul (le_max_right _ _) ((Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hτ0) hτ hp1))
        (abs_nonneg τ) (le_trans hL (le_max_right _ _)))
  · exact h2.trans ((mul_one (2 * B)).symm.le.trans (mul_le_mul (le_max_left _ _)
      (Real.one_le_rpow (not_le.mp hτ).le hp0.le) zero_le_one
      (le_trans (by positivity) (le_max_left _ _))))

private lemma inIntrinsicHolder_of_isTrigGauss {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : PhaseSpace 1 → ℝ} (hu : IsTrigGauss u) : InIntrinsicHolder θ α u := by
  suffices h : ∀ (N : ℕ) (a : ℝ) (f : PhaseSpace 1 → ℝ),
      0 < a → Nat.ceil (a / min 1 θ) ≤ N → IsTrigGauss f → InIntrinsicHolder θ a f from
    h _ α u hα le_rfl hu
  have hY_h : ∀ {a : ℝ} {f : PhaseSpace 1 → ℝ}, 0 < a → a ≤ θ → IsTrigGauss f →
      InYHolder θ a f := fun {a f} ha haθ hf ↦ by
    obtain ⟨B, hB, hB_bd⟩ := isTrigGauss_bounded hf
    obtain ⟨_, _, BY, hBY, hBY_bd⟩ := isTrigGauss_Y_props hf
    exact inYHolder_of_bound (C := max (2 * B) BY) fun z τ _ ↦
      holder_bound_of_lip (div_pos ha hθ) ((div_le_one hθ).mpr haθ) hB hBY (hBY_bd z τ)
        ((abs_sub _ _).trans ((add_le_add (hB_bd _) (hB_bd _)).trans_eq (by ring)))
  have hZ_h : ∀ {a : ℝ} {f : PhaseSpace 1 → ℝ}, 0 < a → a ≤ 1 → IsTrigGauss f →
      ∀ i : Fin 1, InZHolder i a f := fun {a f} ha ha1 hf i ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain ⟨B, hB, hB_bd⟩ := isTrigGauss_bounded hf
    obtain ⟨_, _, BZ, hBZ, hBZ_bd⟩ := isTrigGauss_Z_props hf
    have hBZ_bd' : ∀ z τ, |f (expZ (EuclideanSpace.single 0 1) τ z) - f z| ≤ BZ * |τ| :=
      fun z τ ↦ hBZ_bd z τ
    exact inZHolder_of_bound (C := max (2 * B) BZ) fun z τ _ ↦
      holder_bound_of_lip ha ha1 hB hBZ (hBZ_bd' z τ)
        ((abs_sub _ _).trans ((add_le_add (hB_bd _) (hB_bd _)).trans_eq (by ring)))
  intro N; induction N with
  | zero =>
    intro a _ ha hn _
    exact absurd (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos ha (lt_min zero_lt_one hθ))) hn)
      (Nat.lt_irrefl 0)
  | succ N ih =>
    intro a f ha hn hf
    have hstep : ∀ c : ℝ, min 1 θ ≤ c → c < a → Nat.ceil ((a - c) / min 1 θ) ≤ N :=
      fun c hc hca ↦ by
        have hm : 0 < min 1 θ := lt_min zero_lt_one hθ
        have hlt : Nat.ceil ((a - c) / min 1 θ) < Nat.ceil (a / min 1 θ) := by
          by_contra hle; push Not at hle
          have : (a - c) / min 1 θ ≤ a / min 1 θ - 1 := by
            rw [sub_div]; linarith [(one_le_div hm).mpr hc]
          have := Nat.ceil_lt_add_one (div_pos (sub_pos.mpr hca) hm).le
          have := Nat.le_ceil (a / min 1 θ)
          have : (Nat.ceil (a / min 1 θ) : ℝ) ≤ (Nat.ceil ((a - c) / min 1 θ) : ℝ) :=
            Nat.cast_le.mpr hle
          linarith
        exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hn)
    obtain ⟨hYd, hYg, _⟩ := isTrigGauss_Y_props hf
    obtain ⟨hZd, hZg, _⟩ := isTrigGauss_Z_props hf
    have hZd' : ∀ (i : Fin 1) (z : PhaseSpace 1), ZDifferentiableAt (coordBasis i) f z :=
      fun i z ↦ by obtain rfl := Fin.eq_zero i; exact hZd z
    by_cases h1 : a ≤ min 1 θ
    · exact (inIntrinsicHolder_iff_le_min hθ ha h1 f).mpr
        ⟨hY_h ha (h1.trans (min_le_right _ _)) hf, hZ_h ha (h1.trans (min_le_left _ _)) hf⟩
    · by_cases hmax : a ≤ max 1 θ
      · by_cases hθ1 : θ < 1
        · have hθa : θ < a := lt_of_not_ge (min_eq_right hθ1.le ▸ h1)
          have ha1 : a ≤ 1 := max_eq_left hθ1.le ▸ hmax
          exact (inIntrinsicHolder_iff_mid_lt hθ hθ1 hθa ha1 f).mpr
            ⟨hYd, ih (a - θ) (YDeriv f) (sub_pos.mpr hθa)
              (hstep θ (min_le_right _ _) hθa) hYg, hZ_h ha ha1 hf⟩
        · have h1θ : 1 < θ := lt_of_le_of_ne (le_of_not_gt hθ1)
            fun h ↦ by subst h; simp only [min_self, max_self] at h1 hmax; exact h1 hmax
          have h1a : 1 < a := lt_of_not_ge (min_eq_left h1θ.le ▸ h1)
          refine (inIntrinsicHolder_iff_mid_gt h1θ h1a (max_eq_right h1θ.le ▸ hmax) f).mpr
            ⟨hY_h ha (max_eq_right h1θ.le ▸ hmax) hf, hZd', fun i ↦ by
              obtain rfl := Fin.eq_zero i
              exact ih (a - 1) (ZiDeriv 0 f) (sub_pos.mpr h1a)
                (hstep 1 (min_le_left _ _) h1a) hZg⟩
      · have hgt : max 1 θ < a := lt_of_not_ge hmax
        have h1a : 1 < a := lt_of_le_of_lt (le_max_left _ _) hgt
        have hθa : θ < a := lt_of_le_of_lt (le_max_right _ _) hgt
        exact (inIntrinsicHolder_iff_gt_max hθ hgt f).mpr
          ⟨hYd, ih (a - θ) (YDeriv f) (sub_pos.mpr hθa) (hstep θ (min_le_right _ _) hθa) hYg,
            hZd', fun i ↦ by
              obtain rfl := Fin.eq_zero i
              exact ih (a - 1) (ZiDeriv 0 f) (sub_pos.mpr h1a)
                (hstep 1 (min_le_left _ _) h1a) hZg⟩

/-- Non-vacuity witness: the smooth test function $u(t, x, v) = \cos(x_0) e^{-v_0^2}$ on
$\mathbb{G}(\mathbb{R}^1)$ satisfies $u \in C^\alpha$ with strictly positive seminorm
$\|u\|_{C^\alpha} > 0$ for every $\vartheta, \alpha > 0$. -/
theorem exists_nontrivial_inIntrinsicHolder :
    ∃ u : PhaseSpace 1 → ℝ, ∀ {θ α : ℝ}, 0 < θ → 0 < α →
      InIntrinsicHolder θ α u ∧ 0 < intrinsicHolderSeminorm θ α u := by
  let u : PhaseSpace 1 → ℝ := fun z ↦ Real.cos (z.x.ofLp 0) * Real.exp (-(z.v.ofLp 0) ^ 2)
  have hu_tg : IsTrigGauss u := ⟨1, fun _ ↦ 1, fun _ ↦ 0, funext fun z ↦ by
    simp [u, trigGaussEval]⟩
  refine ⟨u, fun {θ α} hθ hα ↦ ⟨inIntrinsicHolder_of_isTrigGauss hθ hα hu_tg, ?_⟩⟩
  by_contra hle; push Not at hle
  have hsem0 := le_antisymm hle (intrinsicHolderSeminorm_nonneg θ α u)
  obtain ⟨c, _, hbd⟩ := intrinsicTaylor_bound (d := 1) hθ hα
  let z₀ : PhaseSpace 1 := ⟨0, 0, 0⟩; let K : ℕ := Nat.floor (α / (1 + θ)) + 1
  let coeff : ℕ → ℝ := fun m ↦ if homDeg θ 0 (fun _ : Fin 1 ↦ m) 0 < α then
    mixedDeriv 0 (fun _ : Fin 1 ↦ m) 0 u z₀ / (m.factorial : ℝ) else 0
  have hpoly : ∀ r : ℝ, Real.cos r = ∑ m ∈ Finset.range K, coeff m * r ^ m := fun r ↦ by
    let zr : PhaseSpace 1 := ⟨0, EuclideanSpace.single 0 r, 0⟩
    have hrem := hbd (inIntrinsicHolder_of_isTrigGauss hθ hα hu_tg) z₀ zr
    rw [hsem0, mul_zero, zero_mul] at hrem
    rw [← show u zr = Real.cos r by simp [u, zr], sub_eq_zero.mp (abs_nonpos_iff.mp hrem),
      intrinsicTaylorPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hα⟩ h]
    have hk0 : 0 ∈ Finset.range (Nat.floor (α / θ) + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hβ0 : (0 : Fin 1 → ℕ) ∈
        Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (Nat.floor α + 1)) :=
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos _)
    rw [Finset.sum_eq_single 0 (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
        fun _ _ ↦ by split_ifs <;> simp [zr, z₀, zero_pow hk]) (fun h ↦ absurd hk0 h)]
    refine Finset.sum_bij (fun γ _ ↦ γ 0) (fun _ hγ ↦ (Fintype.mem_piFinset.mp hγ) 0)
      (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
      (fun m hm ↦ ⟨fun _ ↦ m, Fintype.mem_piFinset.mpr fun i ↦ by fin_cases i; exact hm, rfl⟩)
      (fun γ _ ↦ ?_)
    rw [Finset.sum_eq_single 0 (fun β _ hβ ↦ by
      have hβ0' : β 0 ≠ 0 := fun h0 ↦ hβ (funext fun i ↦ by fin_cases i; exact h0)
      rw [show multiPow (zr.v - z₀.v) β = 0 by rw [multiPow_apply]; simp [zr, z₀, zero_pow hβ0']]
      split_ifs <;> ring) (fun h ↦ absurd hβ0 h)]
    have hγ_eq : (fun _ : Fin 1 ↦ γ 0) = γ := funext fun i ↦ by fin_cases i; rfl
    dsimp only [coeff]; rw [hγ_eq]
    split_ifs <;> simp [zr, z₀, multiPow_apply, multiFactorial_apply]
  let P : Polynomial ℝ := (∑ m ∈ Finset.range K, Polynomial.C (coeff m) * Polynomial.X ^ m) - 1
  have hP_eval : ∀ r : ℝ, P.eval r = Real.cos r - 1 := fun r ↦ by
    rw [← Polynomial.coe_evalRingHom, map_sub, map_one, map_sum,
      show (∑ x ∈ Finset.range K, Polynomial.evalRingHom r (Polynomial.C (coeff x) *
        Polynomial.X ^ x)) - 1 = (∑ m ∈ Finset.range K, coeff m * r ^ m) - 1 by
          simp [Polynomial.coe_evalRingHom], hpoly]
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree ≤ K :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hm).le) (by simp))
    have hsub : (Finset.range (K + 2)).image (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi)) ⊆
        P.roots.toFinset := fun x hx ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, hP_eval,
        Real.cos_nat_mul_two_pi, sub_self]
    have hinj : Function.Injective (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi)) := fun _ _ hab ↦
      Nat.cast_injective ((mul_right_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)) hab)
    have hcard : K + 2 ≤ P.natDegree := calc
      K + 2 = ((Finset.range (K + 2)).image (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi))).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hpi := hP_eval Real.pi
  rw [hP_zero, Polynomial.eval_zero, Real.cos_pi] at hpi; norm_num at hpi

/-- Remark 2.8 (`rem-dx-dv`, non-commutativity of $Y$ and $Z_i$): there exists a function $u$
belonging to $C^\alpha(\mathbb{G}(\mathbb{R}^1))$ for all $\vartheta, \alpha > 0$ and a point
$z$ such that $Z_0 (Y u)(z) \ne Y (Z_0 u)(z)$. -/
theorem exists_ZiDeriv_YDeriv_ne :
    ∃ (u : PhaseSpace 1 → ℝ) (z : PhaseSpace 1),
      (∀ {θ α : ℝ}, 0 < θ → 0 < α → InIntrinsicHolder θ α u) ∧
        ZiDeriv 0 (YDeriv u) z ≠ YDeriv (ZiDeriv 0 u) z := by
  let u : PhaseSpace 1 → ℝ := fun z ↦ Real.cos (z.x.ofLp 0) * Real.exp (-(z.v.ofLp 0) ^ 2)
  have hu_tg : IsTrigGauss u := ⟨1, fun _ ↦ 1, fun _ ↦ 0, funext fun z ↦ by
    simp [u, trigGaussEval]⟩
  have hu_all : ∀ {θ α : ℝ}, 0 < θ → 0 < α → InIntrinsicHolder θ α u :=
    fun hθ hα ↦ inIntrinsicHolder_of_isTrigGauss hθ hα hu_tg
  let z : PhaseSpace 1 := ⟨0, EuclideanSpace.single 0 (Real.pi / 2), 0⟩
  refine ⟨u, z, hu_all, ?_⟩
  have hcomm := (XiDeriv_eq_commutator (θ := 1) (α := 3) zero_lt_one (by norm_num)
    (hu_all zero_lt_one (by norm_num)) 0 z).2
  have hXi : XiDeriv 0 u z = -1 := by
    have hfun : (fun r : ℝ ↦ u ⟨z.t, z.x + r • coordBasis 0, z.v⟩) =
        fun r ↦ Real.cos (Real.pi / 2 + r) := by ext r; simp [u, z, coordBasis_apply]
    have hd : HasDerivAt (fun r : ℝ ↦ Real.cos (Real.pi / 2 + r)) (-1) 0 := by
      have hlin : HasDerivAt (fun r : ℝ ↦ Real.pi / 2 + r) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (Real.pi / 2)
      simpa [Function.comp_def, Real.sin_pi_div_two] using
        (Real.hasDerivAt_cos (Real.pi / 2 + 0)).comp 0 hlin
    change deriv (fun r : ℝ ↦ u ⟨z.t, z.x + r • coordBasis 0, z.v⟩) 0 = -1
    rw [hfun, hd.deriv]
  intro heq; rw [heq, sub_self] at hcomm; linarith

end Papers.arxiv_2309_16350
