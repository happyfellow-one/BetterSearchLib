-- Modified from kiranandcode/searchlib bd8e3e4 to add native tests and benchmarks.
import Lake
open Lake DSL

package «searchlib» where

@[default_target]
lean_lib SearchLib where
  roots := #[`SearchLib, `SearchLib.Launcher]
  defaultFacets := #[LeanLib.staticFacet]

lean_exe bench where
  root := `Bench

@[test_driver]
lean_exe tests where
  root := `testis
