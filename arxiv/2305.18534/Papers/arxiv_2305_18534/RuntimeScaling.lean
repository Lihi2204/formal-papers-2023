module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Chan, Simon C. Benjamin, "Actis: A
   Strictly Local Union-Find Decoder", arXiv:2305.18534, https://arxiv.org/abs/2305.18534, DOI:
   https://doi.org/10.22331/q-2023-11-14-1183. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18534.StrictlyLocalUF
import Mathlib.Tactic.Linarith

/-!
# Runtime Scaling & Countdown-Reset Peak Formula for Actis (SLUF)

Formalizes the quantitative runtime scaling claims of Tim Chan and Simon C. Benjamin,
*Actis: A Strictly Local Union-Find Decoder* (`arXiv:2305.18534`, Sections 4.3 and 5):

## Main definitions

* `Papers.arxiv_2305_18534.svCountdownResets`: number of controller countdown resets to `span`
  or `span + 1` during syndrome validation with `r` growth rounds (`main.tex`, Section 5,
  L1592–1601).

## Main results

* `Papers.arxiv_2305_18534.countdown_resets_eq`: exact closed form
  `svCountdownResets r = max 3 (4 * r - 1)` for all `r : ℕ`.
* `Papers.arxiv_2305_18534.countdown_resets_small`: concrete values for `r = 0, 1, 2`.
* `Papers.arxiv_2305_18534.sluf_staging_signalling_overhead_2D` and
  `Papers.arxiv_2305_18534.sluf_staging_signalling_overhead_3D`: across `r ≤ d` growth rounds,
  total staging and signalling wait `(4 * r + 3) * (span + 1)` is `O(d^2) ≤ O(N)` (`≤ 14 * N`)
  for both 2D (`N = d (d + 1)`) and 3D (`τ = d`, `N = d^2 (d + 1)`) surface codes (`main.tex`,
  Section 4.3, L1493–1504).
-/

public section

namespace Papers.arxiv_2305_18534

/-- Number of times Algorithm 5 (`AdvanceLocalController`) resets `countdown` to `span` or
`span + 1` during syndrome validation with `r : ℕ` growth rounds (`main.tex`, Section 5,
L1592–1601):
- `0` or `1` growth rounds: `3` resets (`growing → merging`, `merging → presyncing`,
  `presyncing → syncing`);
- each additional growth round adds `4` resets (`syncing → growing`, `growing → merging`,
  `merging → presyncing`, `presyncing → syncing`). -/
def svCountdownResets : ℕ → ℕ
  | 0 => 3
  | 1 => 3
  | r + 2 => svCountdownResets (r + 1) + 4

/-- **Section 5 Countdown-Reset Peak Formula** (`main.tex`, Section 5, L1592–1601):
for every `r ≥ 0` growth rounds of syndrome validation, the SLUF controller resets `countdown` to
`span` or `span + 1` exactly `max 3 (4 * r - 1)` times. -/
theorem countdown_resets_eq (r : ℕ) : svCountdownResets r = max 3 (4 * r - 1) := by
  match r with
  | 0 => rfl
  | 1 => rfl
  | r + 2 =>
    rw [svCountdownResets, countdown_resets_eq (r + 1)]
    omega

/-- Concrete values stated in `main.tex`, Section 5, L1593–1597 (`r = 0, 1, 2`). -/
theorem countdown_resets_small :
    svCountdownResets 0 = 3 ∧ svCountdownResets 1 = 3 ∧ svCountdownResets 2 = 7 :=
  ⟨rfl, rfl, rfl⟩

/-- **Section 4.3 Staging & Signalling Overhead Bound (2D Surface Code)** (`main.tex`,
Section 4.3, L1493–1504): on `surfaceCode2DLocal d` (`d ≥ 2`, `span = 2 d`, `N = d (d + 1)`),
across `r ≤ d` growth rounds, the total staging and signalling wait
`(4 * r + 3) * (span + 1)` is `O(d^2) ≤ O(N)` (explicitly `≤ 14 * N`). -/
theorem sluf_staging_signalling_overhead_2D {d r : ℕ} (hd : 2 ≤ d) (hr : r ≤ d) :
    let L := surfaceCode2DLocal d (by omega)
    (4 * r + 3) * (L.span + 1) ≤ 14 * Fintype.card (SurfaceVert2D d) := by
  intro L
  have hspan : L.span = 2 * d := surfaceCode2DLocal_span d (by omega)
  have hcard : Fintype.card (SurfaceVert2D d) = d * (d + 1) := card_surfaceVert2D d
  rw [hspan, hcard]
  nlinarith

/-- **Section 4.3 Staging & Signalling Overhead Bound (3D Surface Code, `τ = d`)** (`main.tex`,
Section 4.3, L1493–1504): on `surfaceCode3DLocal d d` (`d ≥ 2`, `span = 3 d - 1`,
`N = d^2 (d + 1)`), across `r ≤ d` growth rounds, the total staging and signalling wait
`(4 * r + 3) * (span + 1)` is `O(d^2) ≤ O(N)` (explicitly `≤ 14 * N`). -/
theorem sluf_staging_signalling_overhead_3D {d r : ℕ} (hd : 2 ≤ d) (hr : r ≤ d) :
    let L := surfaceCode3DLocal d d (by omega) (by omega)
    (4 * r + 3) * (L.span + 1) ≤ 14 * Fintype.card (SurfaceVert3D d d) := by
  intro L
  have hspan : L.span = 3 * d - 1 := by
    rw [surfaceCode3DLocal_span]; omega
  have hcard : Fintype.card (SurfaceVert3D d d) = d * (d * (d + 1)) := card_surfaceVert3D d d
  rw [hspan, hcard]
  have h1 : 3 * d - 1 + 1 = 3 * d := by omega
  rw [h1]
  have hd2 : 2 * d ≤ d * d := by nlinarith
  nlinarith

end Papers.arxiv_2305_18534
