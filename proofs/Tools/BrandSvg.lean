module

public import Tessella.Native.FloatUtil

/-!
# Shared SVG helpers for Lean-drawn marks

Every mark is drawn on a 100 × 100 canvas in two palettes, light and dark. Coordinates
arrive here as floating-point projections of exact models; this module only formats them.
-/

public section

namespace Tools.BrandSvg

structure Palette where
  ink : String
  muted : String
  paper : String
  accent : String
  gold : String
  blue : String
  /-- Width of primary strokes: outlines, number lines, rule bars. -/
  stroke : Float
  /-- Width of secondary strokes: tile edges, circles, stems. -/
  thin : Float
  /-- Opacity of flat tile fills. -/
  fill : Float

/-- The light palette shares its colours with the Tessella logo. -/
def light : Palette :=
  { ink := "#17254a", muted := "#53617e", paper := "#f5efe2", accent := "#c85c43",
    gold := "#d9a441", blue := "#7182bd", stroke := 3, thin := 1.5, fill := 0.26 }

/-- The dark palette shares its colours with the dark Tessella logo; strokes are heavier. -/
def dark : Palette :=
  { ink := "#f2eadc", muted := "#a4b4d2", paper := "#20263e", accent := "#ed876b",
    gold := "#efbd5a", blue := "#9aaee4", stroke := 3.5, thin := 1.8, fill := 0.5 }

/-- A decimal with at most two places and no trailing zeros. -/
def fmt (x : Float) : String :=
  let scaled := Float.round (x * 100)
  let negative := scaled < 0
  let n := (Float.abs scaled).toUInt64.toNat
  let whole := toString (n / 100)
  let cents := n % 100
  let fraction :=
    if cents == 0 then ""
    else if cents % 10 == 0 then s!".{cents / 10}"
    else if cents < 10 then s!".0{cents}"
    else s!".{cents}"
  (if negative && n != 0 then "-" else "") ++ whole ++ fraction

abbrev Point := Float × Float

def pointsAttr (points : List Point) : String :=
  " ".intercalate (points.map fun (x, y) => s!"{fmt x},{fmt y}")

def line (a b : Point) (color : String) (width : Float) (extra : String := "") : String :=
  s!"<line x1=\"{fmt a.1}\" y1=\"{fmt a.2}\" x2=\"{fmt b.1}\" y2=\"{fmt b.2}\" " ++
    s!"stroke=\"{color}\" stroke-width=\"{fmt width}\" stroke-linecap=\"round\"{extra}/>"

def polyline (points : List Point) (color : String) (width : Float) : String :=
  s!"<polyline points=\"{pointsAttr points}\" fill=\"none\" stroke=\"{color}\" " ++
    s!"stroke-width=\"{fmt width}\" stroke-linecap=\"round\" stroke-linejoin=\"round\"/>"

def polygon (points : List Point) (fill : String) (fillOpacity : Float) (stroke : String)
    (width : Float) : String :=
  s!"<polygon points=\"{pointsAttr points}\" fill=\"{fill}\" " ++
    s!"fill-opacity=\"{fmt fillOpacity}\" stroke=\"{stroke}\" stroke-width=\"{fmt width}\" " ++
    "stroke-linejoin=\"round\"/>"

def circle (centre : Point) (radius : Float) (fill : String) (stroke : String := "none")
    (width : Float := 0) (fillOpacity : Float := 1) : String :=
  let strokeAttrs :=
    if stroke == "none" then "" else s!" stroke=\"{stroke}\" stroke-width=\"{fmt width}\""
  let opacity := if fillOpacity == 1 then "" else s!" fill-opacity=\"{fmt fillOpacity}\""
  s!"<circle cx=\"{fmt centre.1}\" cy=\"{fmt centre.2}\" r=\"{fmt radius}\" " ++
    s!"fill=\"{fill}\"{opacity}{strokeAttrs}/>"

def document (title description body : String) (defs : String := "") : String :=
  "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 100 100\">" ++
    s!"<title>{title}</title><metadata>{description}</metadata>" ++
    (if defs == "" then "" else s!"<defs>{defs}</defs>") ++ body ++ "</svg>\n"

end Tools.BrandSvg
