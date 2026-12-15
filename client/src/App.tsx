import { Switch, Route, Router } from "wouter";
import { Toaster } from "@/components/ui/toaster";
import { TooltipProvider } from "@/components/ui/tooltip";
import BooksIndex from "@/pages/books-index";
import BookHome from "@/pages/book-home";
import BookPartPage from "@/pages/book-part";
import BookChapterPage from "@/pages/book-chapter";
import Book2Home from "@/pages/book-2-home";
import Explore from "@/pages/home";
import ProofScopePage from "@/pages/proof-scope";
import LeanSourcePage from "@/pages/lean-source";
import NotFound from "@/pages/not-found";
import { PwaUpdate } from "@/components/pwa-update";
import { lazy, Suspense } from "react";

const E8Explorer = lazy(() => import("@/pages/e8"));

// Support sub-path deploys (e.g. GitHub Pages at /Tessella/).
const routerBase = import.meta.env.BASE_URL.replace(/\/$/, "");

function AppRouter() {
  return (
    <Router base={routerBase}>
      <Switch>
        <Route path="/" component={BooksIndex} />
        <Route path="/book-1" component={BookHome} />
        <Route path="/book-1/part/:partId">
          {(params) => <BookPartPage key={params.partId} partId={params.partId} />}
        </Route>
        <Route path="/book-1/chapter/:chapterId">
          {(params) => <BookChapterPage key={params.chapterId} chapterId={params.chapterId} />}
        </Route>
        <Route path="/book-1/explore" component={Explore} />
        <Route path="/book-1/proof" component={ProofScopePage} />
        <Route path="/source/:module" component={LeanSourcePage} />
        <Route path="/book-2" component={Book2Home} />
        <Route path="/book-2/e8">
          <Suspense fallback={<p role="status">Loading E8 explorer...</p>}>
            <E8Explorer />
          </Suspense>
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
