module

public import Vir.Resources.Assets

public def TessellaWasm.Resources.resources : Vir.Resources.ResourceSet :=
  include_vir_assets (modules := #[TessellaWasm.Generator])
