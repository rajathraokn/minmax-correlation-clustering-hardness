import LineLocal
import LinePlanar

/-! The global density threshold need never hold separately on each
plane. Discard anchors locally with too few good directions and charge
them in expectation using the sampler. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

noncomputable def surprise (S : Finset (Vec F n)) (W : Vec F n → Vec F n → ℝ)
    (ε : ℝ) (x : Vec F n) (u : Seeds F n) : ℝ :=
  if x ∈ S ∧ u ∈ poor W ε x then (Fintype.card F : ℝ)^2 else 0

theorem surprise_cost (S : Finset (Vec F n)) (W : Vec F n → Vec F n → ℝ)
    (ε ρ : ℝ) (hρ : 0 ≤ ρ)
    (few : ∀ x ∈ S, ((poor W ε x).card : ℝ) ≤ ρ * (Fintype.card (Vec F n) : ℝ)^2) :
    ∑ w : Plane F n, ∑ a : F × F, surprise S W ε (onPlane w a) w.2 ≤
      ρ * (Fintype.card (Vec F n) : ℝ)^3 * (Fintype.card F : ℝ)^4 := by
  let N := (Fintype.card (Vec F n) : ℝ)
  let q := (Fintype.card F : ℝ)
  have bound (x) : ∑ u, surprise S W ε x u ≤ ρ*N^2*q^2 := by
    by_cases h : x ∈ S
    · simp only [surprise,h,true_and,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (few x h) (by positivity)
    · simp [surprise,h]
      positivity
  rw [sum_comm]
  simp_rw [plane_center _ (surprise S W ε)]
  refine (sum_le_sum (s := univ) (fun _ => fun _ => sum_le_sum (s := univ)
    (fun x _ => bound x))).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,N,q]
  ring

def LocalRows (d : ℕ) (S : Finset (Vec F n)) (W : Vec F n → Vec F n → ℝ)
    (ε ρ : ℝ) (g : Vec F n → Vec F n → F) :=
  ∀ w : Plane F n, ∃ Q : F × F → F → F → F, (∀ a u, Low d (Q a u)) ∧
    ∑ a, (if w.2 ∈ poor W ε (onPlane w a) then 0 else
      localLoss S g (fun _ => Q) w a) ≤ ρ * (Fintype.card F : ℝ)^4

theorem local_to_plane {S : Finset (Vec F n)} {W : Vec F n → Vec F n → ℝ}
    {ε ρ : ℝ} {g : Vec F n → Vec F n → F} (hρ : 0 ≤ ρ)
    (few : ∀ x ∈ S, ((poor W ε x).card : ℝ) ≤ ρ * (Fintype.card (Vec F n) : ℝ)^2)
    (localRows : LocalRows d S W ε ρ g) : PlaneEvidence d S g (ρ+ρ) := by
  choose Q deg budget using localRows
  refine ⟨Q,deg,?_⟩
  let D := fun (w : Plane F n) (a : F × F) =>
    if w.2 ∈ poor W ε (onPlane w a) then (0:ℝ) else localLoss S g Q w a
  have split (w a) : localLoss S g Q w a ≤ D w a + surprise S W ε (onPlane w a) w.2 := by
    by_cases h : onPlane w a ∈ S ∧ w.2 ∈ poor W ε (onPlane w a)
    · simp only [D,h.2,ite_true,surprise,h,zero_add,localLoss]
      refine (sum_le_sum (fun u _ => sum_le_sum (fun t _ => show
        miss (g (onPlane w a) (onPlane w (t,u))) (Q w a u t) ≤ (1 : ℝ) by
          unfold miss; split <;> norm_num))).trans_eq ?_
      simp [pow_two]
    · by_cases s : onPlane w a ∈ S
      · simp [D,surprise,show w.2 ∉ poor W ε (onPlane w a) from fun he => h ⟨s,he⟩]
      · simp [D,surprise,localLoss,s]
  have b := sum_le_sum (s := univ) fun w _ => sum_le_sum (s := univ) fun a _ => split w a
  simp only [sum_add_distrib] at b
  have c : ∑ w, ∑ a, D w a ≤ ∑ _w : Plane F n, ρ * (Fintype.card F : ℝ)^4 :=
    sum_le_sum fun w _ => budget w
  refine (b.trans (add_le_add c (surprise_cost S W ε ρ hρ few))).trans_eq ?_
  simp only [sum_const,card_univ,Plane,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  ring

end General.Compressed.LineTest
