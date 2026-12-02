import Sorting.ElevenTrace

theorem Sorting.low11_by_trace (sound : Sorting.trace_prefix_sound.Statement)
    (existsTable : Sorting.low11_trace_exists.Statement) : Sorting.low_11.Statement := by
  obtain ⟨t, i, ok, width, bound⟩ := existsTable
  have h := sound t i ok 34 (by omega)
  simpa only [width] using h
