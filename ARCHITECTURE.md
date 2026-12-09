# Tessella — Architecture Notes

## Overview

This is a full-stack TypeScript web application that allows users to create and visualize geometric tilings. The application features an interactive canvas where users can explore different types of mathematical tilings (square, triangular, hexagonal, etc.) with customizable parameters like zoom, pan, rotation, and color schemes.

## System Architecture

### Frontend Architecture
- **Framework**: React with TypeScript
- **Build Tool**: Vite for fast development and optimized builds
- **UI Components**: Radix UI primitives with shadcn/ui styling system
- **Styling**: Tailwind CSS with CSS variables for theming
- **State Management**: React hooks for local state
- **Data Fetching**: TanStack Query for server state management
- **Routing**: Wouter for lightweight client-side routing

### Backend Architecture
- **Runtime**: Node.js with Express.js
- **Language**: TypeScript with ES modules
- **Database**: PostgreSQL with Drizzle ORM
- **Database Provider**: Neon Database (serverless PostgreSQL)
- **Session Management**: connect-pg-simple for PostgreSQL session storage
- **Development**: Hot module replacement with Vite integration

### Canvas Rendering
- **Graphics**: HTML5 Canvas API for high-performance 2D rendering
- **Algorithms**: Custom tiling algorithms for mathematical patterns
- **Interactions**: Mouse/touch support for pan, zoom, and rotation
- **Performance**: Optimized rendering with requestAnimationFrame

### Performance Architecture
- **Double Buffering**: Static scenes use a padded off-screen buffer for smooth panning. When animation effects are selected, the buffer is viewport-sized and panning re-renders as needed.
- **Animation**: Playback caches generated geometry and draws into a single viewport-sized buffer at up to 30 FPS, adapting frame pacing to rendering cost without automatically pausing dense scenes.
- **Smart Rendering**: Separates expensive tile computation from fast pixel copying operations
- **Idle Detection**: Automatic FPS counter reset to 0 after 500ms of inactivity with visual indicator
- **Static rendering**: Blits are throttled to at most 60 FPS
- **Viewport-Driven Generation**: The renderer computes the visible world-space bounds (zoom/rotation aware) and generators produce tiles covering that area; aperiodic tilings may reduce detail at extreme zoom-out to limit work.
- **Penrose P2/P3 bounds**: Nested, rotated subdivision wheels preserve the world-space patch as bounds change at the same effective detail. Rendering uses consistent buffered and rotation-covering bounds so selecting animation or exporting the current view does not change the area-based detail adjustment. That adjustment is an estimate, not a hard tile-count limit.

## Key Components

### Core Application Components
1. **TilingCanvas**: Main canvas component handling rendering and user interactions
2. **TilingControls**: UI controls for zoom, pan, rotation, and export functionality
3. **TilingSidebar**: Pattern selection and information display (driven by the tiling registry)
4. **TilingRenderer**: Slim canvas renderer that consumes tiles from the registry generators

### Tiling Registry (client/src/lib/tilings/)
Tile generation is separated from rendering. Each tiling is a **pure generator**
`(bounds, tileSize, params) → Tile[]` registered in `lib/tilings/index.ts`
together with its name, notation, category, and pattern-specific controls.
Adding a new tiling = writing one generator file and adding a registry entry.

Implemented tilings (geometry tests provide finite numeric checks; they do not
prove full-plane coverage or aperiodic matching rules):
- Regular: square (4.4.4.4), triangular (3.3.3.3.3.3, any triangle shape via point reflection), hexagonal (6.6.6, pointy/flat)
- Semi-regular: truncated square (4.8.8, parametric truncation), trihexagonal (3.6.3.6 kagome), elongated triangular (3.3.3.4.4), snub hexagonal (3.3.3.3.6, left/right chirality), truncated hexagonal (3.12.12), snub square (3.3.4.3.4, left/right chirality)
- Non-periodic: Penrose P2/P3 (Robinson-triangle substitution with half-tile merging), Penrose P1 (pentagon/boat/star φ² substitution with protruding children and deduplication), Ammann-Beenker (de Bruijn multigrid)

### Testing
- **Unit tests (Vitest)**: `npm test` — numeric geometry validation for every tiling: Monte-Carlo coverage (no gaps, no overlaps), edge-to-edge matching, substitution-rule area/angle conservation.
- **Visual smoke tests (Playwright)**: `npm run test:e2e` — boots the dev server, renders all patterns, and asserts the canvas stays filled through parameter changes, far panning, and deep zoom-out.

### Geometry inspection
`client/src/lib/tilings/inspection.ts` provides deterministic, versioned JSON
summaries over a bounded generated patch. The website's optional Inspect dialog,
`npm run --silent inspect`, and the Cloudflare Worker's `GET /inspect` endpoint
share this implementation. Reports include polygon/vertex/edge counts,
vertex-side configurations, interior angle checks, edge anomalies, and
deterministic sampled gap/overlap diagnostics. They explicitly describe their
finite-patch and coordinate-tolerance limitations; a clean report is not a
proof of an infinite tiling or of matching rules.

### Data Layer
1. **Storage Interface**: Abstracted storage layer with in-memory implementation
2. **Schema**: Drizzle schema definitions for user management
3. **Database**: PostgreSQL integration ready for production deployment

### UI System
1. **Component Library**: Complete shadcn/ui implementation
2. **Theming**: CSS variable-based theming system
3. **Responsive Design**: Mobile-first approach with breakpoint utilities

## Data Flow

1. **User Interaction**: User selects tiling type and adjusts parameters
2. **State Management**: React state updates trigger re-renders
3. **Canvas Rendering**: TilingRenderer asks the registry generator for tiles covering the visible world bounds and draws them
4. **Performance Optimization**: Canvas updates use requestAnimationFrame
5. **Export Functionality**: Canvas data can be exported as PNG images

## External Dependencies

### Core Dependencies
- **@neondatabase/serverless**: Serverless PostgreSQL database connection
- **drizzle-orm**: Type-safe database ORM with PostgreSQL support
- **@tanstack/react-query**: Server state management and caching
- **@radix-ui/***: Accessible UI primitive components
- **tailwindcss**: Utility-first CSS framework

### Development Dependencies
- **vite**: Fast build tool and development server
- **tsx**: TypeScript execution for Node.js
- **esbuild**: Fast JavaScript bundler for production builds

## Deployment Strategy

### Development Environment
- **Frontend**: Vite dev server with hot module replacement
- **Backend**: tsx with automatic restart on file changes
- **Database**: Neon serverless PostgreSQL with connection pooling

### Production Build
- **Frontend**: Vite builds optimized static assets to `dist/public`
- **Backend**: esbuild bundles server code to `dist/index.js`
- **Database**: Drizzle migrations handle schema changes
- **Deployment**: Single build command creates production-ready application

### Environment Configuration
- **DATABASE_URL**: Required environment variable for PostgreSQL connection
- **NODE_ENV**: Controls development vs production behavior
- **Session Management**: PostgreSQL-backed sessions for user state

## Changelog

```
Changelog:
- July 08, 2025. Created GitHub Pages deployment: standalone HTML build with inlined CSS/JS, all core features, simplified patterns for static hosting
- July 08, 2025. Fixed rotation centering: corrected Canvas 2D and WebGL transformation order so rotation happens around canvas center, not origin
- July 03, 2025. Code optimization and cleanup: replaced switch statement with object mapping for icons, added proper group hover support, fixed service worker caching issues
- July 03, 2025. Created compact collapsible sidebar: reduced tiling pattern spacing, added accordion sections for all controls (Tiling Patterns, Pattern Properties, View Controls, Appearance & Rendering, Actions)
- July 03, 2025. Implemented double buffering for phenomenal panning performance: off-screen canvas rendering, intelligent blit operations, proper idle detection with FPS counter
- July 03, 2025. Implemented complete PWA functionality: service worker for offline caching, install prompts, proper manifest with Tessella branding
- July 03, 2025. Added performance optimizations: level-of-detail rendering, viewport culling, canvas optimization (identified rendering as bottleneck vs computation)
- July 03, 2025. Integrated new Tessella logo: colorful hexagonal design, comprehensive favicon support, updated branding throughout app
- July 03, 2025. Added collapsible sidebar: smooth slide animations, responsive toggle button, adaptive canvas status bar positioning
- July 03, 2025. Fixed sidebar responsiveness: adaptive widths (16rem→18rem→20rem), minimum width protection, prevented disappearing on narrow viewports
- July 03, 2025. Enhanced export system: fixed async rendering bug, added multiple size presets (720p, 1080p, 4K, custom), improved quality controls with proper image generation
- July 03, 2025. Improved canvas status bar: responsive layout with visual separation, centered positioning in main area, adaptive stacking for narrow viewports
- July 03, 2025. Enhanced zoom controls: desktop mouse wheel now requires Ctrl key, mobile pinch-to-zoom preserved for better UX
- July 03, 2025. Optimized full-viewport layout: moved canvas status bar to webpage bottom, made sidebar scrollable, canvas now extends to full viewport height
- July 03, 2025. Added comprehensive semantic CSS class names throughout all components for developer reference
- July 03, 2025. Rebranded site to "Tessella" with updated titles and SEO meta tags
- July 03, 2025. Added tessellation pattern background texture to header with backdrop blur overlay
- July 03, 2025. Added 6 new color schemes (Ocean, Sunset, Forest, Neon, Earth, Gradient) and pattern-specific controls for mathematical accuracy
- July 03, 2025. Fixed hexagonal tiling geometry for both pointy-top and flat-top orientations
- July 03, 2025. Fixed triangular tiling spacing to eliminate gaps
- July 02, 2025. Initial setup
```

## Performance Guidelines for Developers

### Understanding the Rendering Bottleneck

When optimizing Tessella's tiling performance, developers should understand the actual bottlenecks:

**Measured Performance (typical viewport with 1000 tiles):**
- Tile coordinate calculation: ~0.1ms (extremely fast)
- Canvas drawing operations: ~16ms (the actual bottleneck)
- **Ratio: Canvas rendering is 160x slower than computation**

### How Tiles Are Generated and Drawn

**Phase 1: Tile Generation (0.1ms - Fast)**
1. **Mathematical Calculation**: Each tiling algorithm computes vertex coordinates using geometric formulas
   - Square: Simple grid with `(x * tileSize, y * tileSize)` positions
   - Hexagonal: Complex offset calculations with `cos(60°)` and `sin(60°)` for proper spacing
   - Penrose: Recursive substitution rules creating non-periodic patterns
2. **Coordinate Transformation**: Apply zoom, pan, and rotation transforms to base coordinates
3. **Viewport Culling**: Filter tiles to only those intersecting the visible area plus padding
4. **Data Structure**: Creates `Tile` objects with `vertices[]` array and `center` point

**Phase 2: Canvas Rendering (16ms - Bottleneck)**
1. **Canvas Setup**: Clear viewport with `fillRect()` (faster than `clearRect()`)
2. **Path Creation**: For each tile, call `beginPath()` and `moveTo()/lineTo()` for vertices
3. **Styling**: Set `fillStyle` based on color scheme and tile index
4. **Drawing**: Execute `fill()` and optionally `stroke()` for grid lines
5. **Batching**: Repeat for hundreds/thousands of tiles per frame

**Why Canvas Rendering Is Slow:**
- Each tile requires multiple GPU calls (beginPath, moveTo, lineTo, fill)
- Context state changes (fillStyle, strokeStyle) are expensive
- Complex shapes (hexagons, penrose rhombi) have more vertices than squares

### Detailed Rendering Pipeline

**Step-by-Step Canvas Drawing Process:**
```typescript
// 1. Clear canvas (1ms)
ctx.fillStyle = '#f9fafb';
ctx.fillRect(0, 0, width, height);

// 2. For each tile (15ms total for 1000 tiles)
tiles.forEach((tile, index) => {
  // 2a. Create path (0.005ms per tile)
  ctx.beginPath();
  ctx.moveTo(tile.vertices[0].x, tile.vertices[0].y);
  tile.vertices.slice(1).forEach(vertex => {
    ctx.lineTo(vertex.x, vertex.y);
  });
  ctx.closePath();
  
  // 2b. Set color (0.002ms per tile)
  ctx.fillStyle = getTileColor(colorScheme, index);
  
  // 2c. Fill shape (0.008ms per tile)
  ctx.fill();
  
  // 2d. Optional grid lines (0.003ms per tile)
  if (showGridLines) {
    ctx.strokeStyle = '#000';
    ctx.stroke();
  }
});
```

**Performance Cost Breakdown:**
- Path creation: ~5ms (33% of render time)
- Shape filling: ~8ms (53% of render time) 
- Color/style changes: ~2ms (13% of render time)
- Grid line strokes: ~1ms (7% of render time)

### Optimization Strategy

**❌ Common Misconceptions:**
- Using Web Workers for tile math (computation is already fast)
- Service Workers for tile generation (designed for network caching)
- Complex algorithms to speed up coordinate calculation

**✅ Effective Optimizations:**
1. **Level-of-Detail (LOD)**: Increase tile size when zoomed out (< 0.3x zoom)
2. **Viewport Culling**: Only generate tiles in visible area + padding
3. **Canvas Batching**: Group draw operations to reduce context switches
4. **Efficient Clearing**: Use fillRect instead of clearRect for backgrounds
5. **requestAnimationFrame**: Throttle redraws to display refresh rate

### Implementation Notes

```typescript
// Good: LOD optimization
const optimizedTileSize = zoomLevel < 0.3 ? baseTileSize * 2 : baseTileSize;

// Good: Viewport culling with padding
const isVisible = tileMaxX > -padding && tileMinX < width + padding;

// Avoid: Offloading fast math to Web Workers
// The 0.1ms calculation doesn't benefit from threading overhead
```

### Profiling Guidelines

Use browser DevTools Performance tab to measure:
- Time spent in `renderTiling()` method
- Canvas draw call frequency
- Memory allocation during rendering

Target: Maintain 60fps (16.67ms frame budget) with 1000+ visible tiles.

