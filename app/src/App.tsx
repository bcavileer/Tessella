import { Switch, Route, Router } from "wouter";
import { Toaster } from "@/ui/toaster";
import { TooltipProvider } from "@/ui/tooltip";
import IndexPage from "@/reader/index-page";
import NotFound from "@/site/not-found";
import { PwaUpdate } from "@/site/pwa-update";
import { lazy, Suspense, useLayoutEffect } from "react";
import { installNavigationScroll } from "@/site/scroll";

const ChapterPage = lazy(() => import("@/reader/chapter-page"));
const BookPage = lazy(() => import("@/reader/book-page"));
const PartPage = lazy(() => import("@/reader/part-page"));
const InstrumentPage = lazy(() => import("@/reader/instrument-page"));
const ProofBrowserPage = lazy(() => import("@/proof/proof-browser-page"));
const LeanSourcePage = lazy(() => import("@/proof/lean-source-page"));

// Support sub-path deploys (e.g. GitHub Pages at /Tessella/).
const routerBase = import.meta.env.BASE_URL.replace(/\/$/, "");

function NavigationScroll() {
  useLayoutEffect(installNavigationScroll, []);
  return null;
}

function RouteLoading({ page }: { page: string }) {
  return <p role="status" data-scroll-pending>Loading {page}...</p>;
}

function AppRouter() {
  return (
    <Router base={routerBase}>
      <NavigationScroll />
      <Switch>
        <Route path="/" component={IndexPage} />
        <Route path="/proofs">
          <Suspense fallback={<RouteLoading page="proofs" />}>
            <ProofBrowserPage />
          </Suspense>
        </Route>
        <Route path="/source/:module">
          {(params) => (
            <Suspense fallback={<RouteLoading page="Lean source" />}>
              <LeanSourcePage key={params.module} />
            </Suspense>
          )}
        </Route>
        <Route path="/books/:bookSlug">
          {(params) => (
            <Suspense fallback={<RouteLoading page="book" />}>
              <BookPage key={params.bookSlug} bookSlug={params.bookSlug} />
            </Suspense>
          )}
        </Route>
        <Route path="/books/:bookSlug/instruments/:instrument">
          {(params) => (
            <Suspense fallback={<RouteLoading page="instrument" />}>
              <InstrumentPage
                key={`${params.bookSlug}/${params.instrument}`}
                bookSlug={params.bookSlug}
                instrument={params.instrument}
              />
            </Suspense>
          )}
        </Route>
        <Route path="/books/:bookSlug/parts/:partKey">
          {(params) => (
            <Suspense fallback={<RouteLoading page="part" />}>
              <PartPage key={`${params.bookSlug}/${params.partKey}`} bookSlug={params.bookSlug} partKey={params.partKey} />
            </Suspense>
          )}
        </Route>
        <Route path="/books/:bookSlug/chapters/:chapterName">
          {(params) => (
            <Suspense fallback={<RouteLoading page="chapter" />}>
              <ChapterPage
                key={`${params.bookSlug}/${params.chapterName}`}
                bookSlug={params.bookSlug}
                chapterName={params.chapterName}
              />
            </Suspense>
          )}
        </Route>
        <Route component={NotFound} />
      </Switch>
    </Router>
  );
}

function App() {
  return (
    <TooltipProvider>
      <Toaster />
      <PwaUpdate />
      <AppRouter />
    </TooltipProvider>
  );
}

export default App;
