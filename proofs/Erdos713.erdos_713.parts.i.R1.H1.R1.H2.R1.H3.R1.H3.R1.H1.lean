import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1_H3_R1

open Filter Topology Asymptotics

theorem OMA.solution :
    OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro f a c hc htend
  have h1 : Tendsto (fun n : ℕ => (f n / (n : ℝ) ^ a) / c) atTop (𝓝 1) := by
    simpa [div_self hc.ne'] using htend.div_const c
  apply isEquivalent_of_tendsto_one
  refine h1.congr fun n => ?_
  simp only [Pi.div_apply, div_div, mul_comm ((n : ℝ) ^ a) c]
